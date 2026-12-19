import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_D1_2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_btenc3_p0 : List (List Int) := [
  [
    Int.negSucc 95885969287154, Int.negSucc 18531348967882, Int.ofNat 139799171575566, Int.ofNat 66034234172439, Int.negSucc 114524367153019, Int.negSucc 104287625140954, Int.ofNat 75064371053742, Int.ofNat 139871656532932,
    Int.ofNat 7755550976785, Int.negSucc 95260373941330, Int.negSucc 11175270239217, Int.ofNat 122289328932329, Int.ofNat 87336607709018, Int.negSucc 47038185446127, Int.negSucc 136357041341019, Int.ofNat 39057025431209,
    Int.negSucc 30312842109023, Int.ofNat 177607311169810, Int.negSucc 328632789299563, Int.ofNat 247811917673034, Int.negSucc 142415866133247, Int.ofNat 213107799148670, Int.ofNat 48768690692757, Int.negSucc 416270444488284,
    Int.ofNat 165484012473867, Int.ofNat 260272526474890, Int.negSucc 175989893335557, Int.negSucc 102343094805650, Int.ofNat 109707280238445, Int.ofNat 26710330785799, Int.negSucc 59112883711848, Int.ofNat 5626793506979,
    Int.ofNat 25208186419695, Int.negSucc 14361644199708, Int.negSucc 2864369652214, Int.ofNat 7556550075375, Int.negSucc 4087636403482, Int.ofNat 377288049761, Int.ofNat 1009831584689, Int.negSucc 922324867009,
    Int.ofNat 497696573822, Int.negSucc 201033824956, Int.ofNat 65543196625, Int.negSucc 17893476568, Int.ofNat 4180945391, Int.negSucc 848181174, Int.ofNat 150861121, Int.negSucc 23689063,
    Int.ofNat 3298763, Int.negSucc 406570, Int.ofNat 43255, Int.negSucc 3566, Int.ofNat 109, Int.ofNat 37, Int.negSucc 11, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 249367066551646, Int.ofNat 52433685774779, Int.negSucc 358409987039580, Int.negSucc 173367795321775, Int.ofNat 295690590523199, Int.ofNat 281287913107713, Int.negSucc 179136629875356, Int.negSucc 359837224246196,
    Int.negSucc 26616745733815, Int.ofNat 252344798466097, Int.ofNat 48988709447997, Int.negSucc 306087464177238, Int.negSucc 240531812387803, Int.ofNat 104675873816936, Int.ofNat 349797520354028, Int.negSucc 82082564292650,
    Int.ofNat 56056753695927, Int.negSucc 450136012406841, Int.ofNat 802402399413124, Int.negSucc 553299263240185, Int.ofNat 332650546616333, Int.negSucc 527520793487756, Int.negSucc 163254512921888, Int.ofNat 1031428650816055,
    Int.negSucc 342373682895969, Int.negSucc 667130896689392, Int.ofNat 388325743431324, Int.ofNat 281382261379080, Int.negSucc 248095045099157, Int.negSucc 90888634050175, Int.ofNat 140772846874438, Int.ofNat 3860519134219,
    Int.negSucc 69115991665068, Int.ofNat 30008307079048, Int.ofNat 14660088575653, Int.negSucc 22146161035171, Int.ofNat 9810782850445, Int.ofNat 638803799217, Int.negSucc 3799181143849, Int.ofNat 2985276260100,
    Int.negSucc 1523706719838, Int.ofNat 596623714129, Int.negSucc 190550253891, Int.ofNat 51244686474, Int.negSucc 11834455859, Int.ofNat 2378146995, Int.negSucc 419683221, Int.ofNat 65474752,
    Int.negSucc 9066993, Int.ofNat 1111097, Int.negSucc 117072, Int.ofNat 9338, Int.negSucc 171, Int.negSucc 139, Int.ofNat 39, Int.negSucc 7,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 360425036139021, Int.negSucc 83194237914840, Int.ofNat 509020442284319, Int.ofNat 253463416895329, Int.negSucc 423600642033327, Int.negSucc 424176567662048, Int.ofNat 230782648593427, Int.ofNat 513247776084646,
    Int.ofNat 49784686879356, Int.negSucc 372760924593233, Int.negSucc 105681376190494, Int.ofNat 421471253186603, Int.ofNat 371086063667422, Int.negSucc 120383491713186, Int.negSucc 497145553767130, Int.ofNat 84499272761479,
    Int.negSucc 41243624440346, Int.ofNat 630110132497613, Int.negSucc 1068335860044872, Int.ofNat 640409282418179, Int.negSucc 415106168078058, Int.ofNat 715897602112013, Int.ofNat 299535573302354, Int.negSucc 1401202905593228,
    Int.ofNat 341198774168087, Int.ofNat 946720012806483, Int.negSucc 439871041151865, Int.negSucc 432931578681207, Int.ofNat 293171848548589, Int.ofNat 168769201770521, Int.negSucc 180550084672420, Int.negSucc 38055023039317,
    Int.ofNat 106077903453181, Int.negSucc 30437350381056, Int.negSucc 33856417969506, Int.ofNat 36378096540517, Int.negSucc 12731523585176, Int.negSucc 3771759809404, Int.ofNat 7551593134438, Int.negSucc 5344742329271,
    Int.ofNat 2604874493146, Int.negSucc 991838403445, Int.ofNat 310667029554, Int.negSucc 82328461109, Int.ofNat 18790921156, Int.negSucc 3739464118, Int.ofNat 654542603, Int.negSucc 101415629,
    Int.ofNat 13960529, Int.negSucc 1700062, Int.ofNat 177198, Int.negSucc 13593, Int.ofNat 48, Int.ofNat 273, Int.negSucc 75, Int.ofNat 14,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 401803871331290, Int.ofNat 98098242531191, Int.negSucc 560964968565424, Int.negSucc 284716121933769, Int.ofNat 469441901975765, Int.ofNat 485642694840889, Int.negSucc 236861435918573, Int.negSucc 567241208042545,
    Int.negSucc 63796113955759, Int.ofNat 421323266194411, Int.ofNat 143156194122338, Int.negSucc 454578449183800, Int.negSucc 430664108070897, Int.ofNat 111716002641783, Int.ofNat 548090914573617, Int.negSucc 69332209533909,
    Int.ofNat 17292305012942, Int.negSucc 687772151638348, Int.ofNat 1124669420175156, Int.negSucc 598864395734544, Int.ofNat 415871735184390, Int.negSucc 764691581193600, Int.negSucc 379675348088604, Int.ofNat 1496834662149114,
    Int.negSucc 269623582134936, Int.negSucc 1041519071310791, Int.ofNat 402175379800531, Int.ofNat 500661413484030, Int.negSucc 278600883894480, Int.negSucc 215081761116648, Int.ofNat 184034266208074, Int.ofNat 66289044096552,
    Int.negSucc 122628318930432, Int.ofNat 24315319025527, Int.ofNat 47065228735376, Int.negSucc 43738101696341, Int.ofNat 13105822383059, Int.ofNat 6307492434649, Int.negSucc 9934527688562, Int.ofNat 6714843268591,
    Int.negSucc 3199281605856, Int.ofNat 1200639322897, Int.negSucc 372158882299, Int.ofNat 97829056882, Int.negSucc 22182036134, Int.ofNat 4389852675, Int.negSucc 764756394, Int.ofNat 118016302,
    Int.negSucc 16188167, Int.ofNat 1963791, Int.negSucc 203277, Int.ofNat 15189, Int.ofNat 102, Int.negSucc 361, Int.ofNat 98, Int.negSucc 19,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 308640495948336, Int.negSucc 79137988402865, Int.ofNat 426328853501164, Int.ofNat 220320749979566, Int.negSucc 358538084440316, Int.negSucc 382126939223551, Int.ofNat 167380554336251, Int.ofNat 432254973943820,
    Int.ofNat 55039845111354, Int.negSucc 327661652540435, Int.negSucc 128084839810282, Int.ofNat 338157970517228, Int.ofNat 342876495421876, Int.negSucc 69694690179169, Int.negSucc 416626929334893, Int.ofNat 35390317833616,
    Int.ofNat 6924888048074, Int.ofNat 518108830508912, Int.negSucc 816640196514140, Int.ofNat 378693824716123, Int.negSucc 287093061120485, Int.ofNat 564116248606680, Int.ofNat 323740392759042, Int.negSucc 1102934438697376,
    Int.ofNat 129180202928711, Int.ofNat 788486252263304, Int.negSucc 245889990013242, Int.negSucc 396020765239961, Int.ofNat 178548129590464, Int.ofNat 184134564009496, Int.negSucc 128207194880111, Int.negSucc 68356121106727,
    Int.ofNat 97154830191463, Int.negSucc 11498146013936, Int.negSucc 42981807231388, Int.ofNat 35885618856435, Int.negSucc 9240964030461, Int.negSucc 6394522030767, Int.ofNat 8741302486745, Int.negSucc 5710146394133,
    Int.ofNat 2672624945474, Int.negSucc 991295009343, Int.ofNat 304626946344, Int.negSucc 79535054311, Int.ofNat 17933323517, Int.negSucc 3532174003, Int.ofNat 612829180, Int.negSucc 94239647,
    Int.ofNat 12886114, Int.negSucc 1557690, Int.ofNat 160147, Int.negSucc 11642, Int.negSucc 206, Int.ofNat 321, Int.negSucc 87, Int.ofNat 17,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 128837520861724, Int.ofNat 36087227064532, Int.negSucc 174304540847207, Int.negSucc 93380015188438, Int.ofNat 147915944118619, Int.ofNat 166903143617620, Int.negSucc 57993592399165, Int.negSucc 177668604941954,
    Int.negSucc 28025555725481, Int.ofNat 139970090507927, Int.ofNat 68296799330587, Int.negSucc 132038747397291, Int.negSucc 152927890563579, Int.ofNat 15860834415811, Int.ofNat 170328668291094, Int.negSucc 62576710717,
    Int.negSucc 19100354124180, Int.negSucc 208256668459720, Int.ofNat 302391842741652, Int.negSucc 92569331918581, Int.ofNat 94628072984294, Int.negSucc 217088016446172, Int.negSucc 160748032186312, Int.ofNat 421866824819627,
    Int.ofNat 8489857622496, Int.negSucc 317965324665701, Int.ofNat 51093478796457, Int.ofNat 173120325705042, Int.negSucc 44476809349788, Int.negSucc 91980757549495, Int.ofNat 41861938766373, Int.ofNat 43203066199046,
    Int.negSucc 42796902839356, Int.negSucc 1402020978105, Int.ofNat 23706666871466, Int.negSucc 16865914709537, Int.ofNat 3129043230024, Int.ofNat 3986810947838, Int.negSucc 4585692149714, Int.ofNat 2847672618581,
    Int.negSucc 1295946017779, Int.ofNat 471543686493, Int.negSucc 142825362543, Int.ofNat 36860793027, Int.negSucc 8231131566, Int.ofNat 1607760427, Int.negSucc 276933910, Int.ofNat 42319346,
    Int.negSucc 5753371, Int.ofNat 690741, Int.negSucc 70019, Int.ofNat 4785, Int.ofNat 208, Int.negSucc 175, Int.ofNat 46, Int.negSucc 9,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 31566679221494, Int.ofNat 5205403260154, Int.negSucc 47039961918583, Int.negSucc 21079696289088, Int.ofNat 38431649116189, Int.ofNat 32017747039385, Int.negSucc 28514196724477, Int.negSucc 46804740096545,
    Int.negSucc 640304721670, Int.ofNat 30554952125125, Int.negSucc 1182937180142, Int.negSucc 43485584504420, Int.negSucc 25717167656082, Int.ofNat 19920475923017, Int.ofNat 46066560741788, Int.negSucc 17889181481501,
    Int.ofNat 14531789468562, Int.negSucc 60349994882516, Int.ofNat 120410601669390, Int.negSucc 100653447346961, Int.ofNat 52216095892222, Int.negSucc 74675227575442, Int.negSucc 9194519713706, Int.ofNat 150152906425423,
    Int.negSucc 71781223596989, Int.negSucc 93374798011994, Int.ofNat 74753659498641, Int.ofNat 34759356906675, Int.negSucc 48390855356940, Int.negSucc 4696215482974, Int.ofNat 25352885712110, Int.negSucc 7590054477586,
    Int.negSucc 7985299245541, Int.ofNat 7521162241964, Int.negSucc 1355945741419, Int.negSucc 1839262932666, Int.ofNat 1706534808252, Int.negSucc 671281440635, Int.ofNat 40310474390, Int.ofNat 123252883124,
    Int.negSucc 94874118402, Int.ofNat 44358869427, Int.negSucc 15714847146, Int.ofNat 4531769548, Int.negSucc 1101584481, Int.ofNat 230329306, Int.negSucc 41955267, Int.ofNat 6716945,
    Int.negSucc 951987, Int.ofNat 120058, Int.negSucc 13452, Int.ofNat 1325, Int.negSucc 116, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 102194370450241, Int.negSucc 25646015665171, Int.ofNat 141776018070248, Int.ofNat 72454721592531, Int.negSucc 119245588845285, Int.negSucc 125034310873607, Int.ofNat 57900849997353, Int.ofNat 143578208001975,
    Int.ofNat 16882410371020, Int.negSucc 108038040927223, Int.negSucc 39204920558867, Int.ofNat 114171212730258, Int.ofNat 111586085066111, Int.negSucc 26033092393343, Int.negSucc 138728429090900, Int.ofNat 15100235899685,
    Int.negSucc 465543797265, Int.ofNat 172554686416268, Int.negSucc 278328581866729, Int.ofNat 137199105963554, Int.negSucc 97642693745527, Int.ofNat 189286840562586, Int.ofNat 103153227923064, Int.negSucc 373987376683407,
    Int.ofNat 53170048424594, Int.ofNat 267430453210153, Int.negSucc 92467878942343, Int.negSucc 132996848527904, Int.ofNat 67982698100176, Int.ofNat 58550407126362, Int.negSucc 47001774810736, Int.negSucc 18555393709357,
    Int.ofNat 32100140247080, Int.negSucc 5893235737977, Int.negSucc 12585269516814, Int.ofNat 11445485832512, Int.negSucc 3337102310243, Int.negSucc 1719607182678, Int.ofNat 2627529993132, Int.negSucc 1762717781140,
    Int.ofNat 836307042526, Int.negSucc 312916032911, Int.ofNat 96767866241, Int.negSucc 25388266866, Int.ofNat 5746998312, Int.negSucc 1135647359, Int.ofNat 197581383, Int.negSucc 30457399,
    Int.ofNat 4174828, Int.negSucc 506529, Int.ofNat 52592, Int.negSucc 3996, Int.negSucc 1, Int.ofNat 87, Int.negSucc 24, Int.ofNat 4,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc3_p1 : List (List Int) := [
  [
    Int.ofNat 88991580371211, Int.ofNat 24528885621981, Int.negSucc 120811827984003, Int.negSucc 64047218748490, Int.ofNat 102634697821771, Int.ofNat 114161106445183, Int.negSucc 41955025859459, Int.negSucc 123022574865791,
    Int.negSucc 18226268964323, Int.ofNat 96411015190962, Int.ofNat 44681763602186, Int.negSucc 92998218208078, Int.negSucc 104180996902631, Int.ofNat 13288908641292, Int.ofNat 118257852880658, Int.negSucc 2744565854256,
    Int.negSucc 11311441371107, Int.negSucc 144370853649344, Int.ofNat 214898199886658, Int.negSucc 72293434378553, Int.ofNat 66358239985643, Int.negSucc 151373968254048, Int.negSucc 108417195331127, Int.ofNat 298395951657373,
    Int.negSucc 1127038607921, Int.negSucc 225960066259581, Int.ofNat 43851163935072, Int.ofNat 122292607142040, Int.negSucc 38450431939294, Int.negSucc 61954654631455, Int.ofNat 33173496655319, Int.ofNat 26349625086934,
    Int.negSucc 29654985155003, Int.ofNat 917832935681, Int.ofNat 14952796505260, Int.negSucc 11300036264234, Int.ofNat 2419443649830, Int.ofNat 2404558850232, Int.negSucc 2937206849533, Int.ofNat 1857654055589,
    Int.negSucc 853912241881, Int.ofNat 312798337189, Int.negSucc 95215146333, Int.ofNat 24669557407, Int.negSucc 5526432910, Int.ofNat 1082369168, Int.negSucc 186866690, Int.ofNat 28614573,
    Int.negSucc 3898651, Int.ofNat 469761, Int.negSucc 48115, Int.ofNat 3460, Int.ofNat 77, Int.negSucc 102, Int.ofNat 27, Int.negSucc 5,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 42715608945111, Int.negSucc 13476657176459, Int.ofNat 55928332076056, Int.ofNat 31447335669595, Int.negSucc 48359814723904, Int.negSucc 58870835585778, Int.ofNat 13618609258610, Int.ofNat 57487203668061,
    Int.ofNat 11421656559008, Int.negSucc 48102632093846, Int.negSucc 29550013954149, Int.ofNat 39735564856241, Int.ofNat 55420734332549, Int.ofNat 817918192782, Int.negSucc 54805509565826, Int.negSucc 6650895884225,
    Int.ofNat 14543801277228, Int.ofNat 64663335998371, Int.negSucc 81976818088166, Int.negSucc 1905894699752, Int.negSucc 17084975110266, Int.ofNat 62100252282450, Int.ofNat 66546196590100, Int.negSucc 122331317765670,
    Int.negSucc 34631172638427, Int.ofNat 103712697000988, Int.ofNat 7151884759722, Int.negSucc 64196387514820, Int.ofNat 2850914537512, Int.ofNat 38292542235500, Int.negSucc 10256846211683, Int.negSucc 20349555264259,
    Int.ofNat 15602959907144, Int.ofNat 2690162712491, Int.negSucc 10188646153152, Int.ofNat 6444557659409, Int.negSucc 804784750515, Int.negSucc 1835014496180, Int.ofNat 1899452968920, Int.negSucc 1135662179375,
    Int.ofNat 505051634801, Int.negSucc 180713722268, Int.ofNat 54015369161, Int.negSucc 13787403767, Int.ofNat 3049488224, Int.negSucc 590616685, Int.ofNat 100968358, Int.negSucc 15328089,
    Int.ofNat 2072031, Int.negSucc 247451, Int.ofNat 24913, Int.negSucc 1663, Int.negSucc 90, Int.ofNat 67, Int.negSucc 18, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6499870361677, Int.ofNat 3697519684673, Int.negSucc 6515109213949, Int.negSucc 5457070412877, Int.ofNat 6492755153585, Int.ofNat 12892087697207, Int.ofNat 4219877971869, Int.negSucc 7233765343619,
    Int.negSucc 4305737022827, Int.ofNat 9090552056202, Int.ofNat 12312136423118, Int.negSucc 1326876502782, Int.negSucc 13662803207258, Int.negSucc 7061734148561, Int.ofNat 6451336152799, Int.ofNat 8689217717631,
    Int.negSucc 11035794078710, Int.negSucc 5338879456988, Int.negSucc 7965209030368, Int.ofNat 35697945362899, Int.negSucc 11764695418319, Int.ofNat 797069737634, Int.negSucc 24181258207923, Int.negSucc 1522296240518,
    Int.ofNat 39325669915146, Int.negSucc 11369338421227, Int.negSucc 28292555411005, Int.ofNat 15220717109691, Int.ofNat 14517803824391, Int.negSucc 14114054523297, Int.negSucc 3818593945895, Int.ofNat 10486849667654,
    Int.negSucc 3712012165478, Int.negSucc 3397479369701, Int.ofNat 4437994119526, Int.negSucc 1963816377354, Int.negSucc 216357160030, Int.ofNat 931138978998, Int.negSucc 758552524067, Int.ofNat 406981413304,
    Int.negSucc 168245092232, Int.ofNat 56866323985, Int.negSucc 16206893855, Int.ofNat 3968496866, Int.negSucc 845515865, Int.ofNat 158219984, Int.negSucc 26204779, Int.ofNat 3864805,
    Int.negSucc 508405, Int.ofNat 58822, Int.negSucc 5555, Int.ofNat 261, Int.ofNat 62, Int.negSucc 27, Int.ofNat 7, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7338887193516, Int.ofNat 758495960481, Int.negSucc 11495928213714, Int.negSucc 4770612466904, Int.ofNat 9124754962838, Int.ofNat 6397073922570, Int.negSucc 8284619777087, Int.negSucc 11308555484625,
    Int.ofNat 460136863164, Int.ofNat 6588587910414, Int.negSucc 2305932403630, Int.negSucc 11282199371996, Int.negSucc 4579492956466, Int.ofNat 6411400269277, Int.ofNat 11199599643610, Int.negSucc 6106903970894,
    Int.ofNat 5844736089286, Int.negSucc 15370225952093, Int.ofNat 33396719163568, Int.negSucc 33149136361520, Int.ofNat 16540062654645, Int.negSucc 20366865676979, Int.ofNat 1862250057574, Int.ofNat 40033772547557,
    Int.negSucc 26258917483473, Int.negSucc 21937544139417, Int.ofNat 24470472959359, Int.ofNat 5834678534510, Int.negSucc 14584061318940, Int.ofNat 1260095106538, Int.ofNat 6818287902361, Int.negSucc 3473613560676,
    Int.negSucc 1411788389261, Int.ofNat 2351155962141, Int.negSucc 972248063678, Int.negSucc 178847748257, Int.ofNat 456824719096, Int.negSucc 299133000440, Int.ofNat 116377294996, Int.negSucc 25744319732,
    Int.negSucc 559692440, Int.ofNat 3341720404, Int.negSucc 1743852937, Int.ofNat 603778777, Int.negSucc 163935311, Int.ofNat 36972414, Int.negSucc 7116207, Int.ofNat 1187222,
    Int.negSucc 173709, Int.ofNat 22523, Int.negSucc 2610, Int.ofNat 276, Int.negSucc 30, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7121716544930, Int.negSucc 1378146538023, Int.ofNat 10377817288567, Int.ofNat 4891601086627, Int.negSucc 8516895377779, Int.negSucc 7741727968844, Int.ofNat 5585858101779, Int.ofNat 10383689035080,
    Int.ofNat 555025806615, Int.negSucc 7083957644869, Int.negSucc 810041407050, Int.ofNat 9107670684444, Int.ofNat 6483109815966, Int.negSucc 3516312265083, Int.negSucc 10131799469920, Int.ofNat 2932251957756,
    Int.negSucc 2232131563691, Int.ofNat 13161058807603, Int.negSucc 24438463673648, Int.ofNat 18363190316227, Int.negSucc 10452152339556, Int.ofNat 15769933403519, Int.ofNat 3672281180323, Int.negSucc 30996182413508,
    Int.ofNat 12205007896826, Int.ofNat 19563528457846, Int.negSucc 13138221050178, Int.negSucc 7784021482973, Int.ofNat 8319481464143, Int.ofNat 2007704866677, Int.negSucc 4516476365350, Int.ofNat 487959191956,
    Int.ofNat 1891146658604, Int.negSucc 1115482803663, Int.negSucc 183010949362, Int.ofNat 556968645646, Int.negSucc 311040374080, Int.ofNat 35935223642, Int.ofNat 70230995096, Int.negSucc 66365064221,
    Int.ofNat 36193145620, Int.negSucc 14698081630, Int.ofNat 4807827013, Int.negSucc 1315500089, Int.ofNat 307879224, Int.negSucc 62536481, Int.ofNat 11133874, Int.negSucc 1749760,
    Int.ofNat 243884, Int.negSucc 30111, Int.ofNat 3220, Int.negSucc 271, Int.ofNat 10, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3472625668616, Int.ofNat 761462644018, Int.negSucc 4951983842547, Int.negSucc 2421908467532, Int.ofNat 4105688339706, Int.ofNat 3988784882496, Int.negSucc 2381610845007, Int.negSucc 4980991683083,
    Int.negSucc 410515985855, Int.ofNat 3550281697287, Int.ofNat 820014992268, Int.negSucc 4184095389031, Int.negSucc 3445454619095, Int.ofNat 1337209312496, Int.ofNat 4837651087099, Int.negSucc 1012106199084,
    Int.ofNat 609375872968, Int.negSucc 6173429831423, Int.ofNat 10805318548966, Int.negSucc 7030893824794, Int.ofNat 4318294899544, Int.negSucc 7133796999395, Int.negSucc 2553556219579, Int.ofNat 14018554773986,
    Int.negSucc 4102452320098, Int.negSucc 9295412979282, Int.ofNat 4927114811132, Int.ofNat 4088305158781, Int.negSucc 3241152024694, Int.negSucc 1428675890745, Int.ofNat 1907588183300, Int.ofNat 164887435902,
    Int.negSucc 994424958706, Int.ofNat 380628675863, Int.ofNat 246688638377, Int.negSucc 325074784291, Int.ofNat 133111803453, Int.ofNat 18049372932, Int.negSucc 59846388105, Int.ofNat 45123970926,
    Int.negSucc 22628365288, Int.ofNat 8766957729, Int.negSucc 2779464051, Int.ofNat 743334751, Int.negSucc 170901882, Int.ofNat 34215561, Int.negSucc 6019324, Int.ofNat 936639,
    Int.negSucc 129433, Int.ofNat 15834, Int.negSucc 1666, Int.ofNat 132, Int.negSucc 2, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1101183321214, Int.negSucc 256048267063, Int.ofNat 1552639011971, Int.ofNat 774023351489, Int.negSucc 1294192512338, Int.negSucc 1299746531749, Int.ofNat 699390121469, Int.ofNat 1566100191367,
    Int.ofNat 153053034011, Int.negSucc 1141450334898, Int.negSucc 329409773415, Int.ofNat 1284819356130, Int.ofNat 1138932833089, Int.negSucc 362418038498, Int.negSucc 1517272898911, Int.ofNat 252725464268,
    Int.negSucc 115165412313, Int.ofNat 1917908445398, Int.negSucc 3245099170191, Int.ofNat 1915990544130, Int.negSucc 1242791407697, Int.ofNat 2171684519094, Int.ofNat 934017242567, Int.negSucc 4266429988588,
    Int.ofNat 999625663691, Int.ofNat 2907125072263, Int.negSucc 1320951941498, Int.negSucc 1343615884210, Int.ofNat 894262912124, Int.ofNat 526312653892, Int.negSucc 556464871998, Int.negSucc 118194382050,
    Int.ofNat 327069178171, Int.negSucc 93921139021, Int.negSucc 103994185979, Int.ofNat 111819488015, Int.negSucc 39161937667, Int.negSucc 11548705182, Int.ofNat 23167163342, Int.negSucc 16397062661,
    Int.ofNat 7990095751, Int.negSucc 3041688267, Int.ofNat 952524296, Int.negSucc 252371299, Int.ofNat 57590157, Int.negSucc 11458322, Int.ofNat 2005243, Int.negSucc 310649,
    Int.ofNat 42761, Int.negSucc 5209, Int.ofNat 543, Int.negSucc 42, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 239302972804, Int.ofNat 57782628970, Int.negSucc 334816961746, Int.negSucc 169078351612, Int.ofNat 280120578661, Int.ofNat 287563785478, Int.negSucc 143810817762, Int.negSucc 338366497054,
    Int.negSucc 36597232620, Int.ofNat 250350813490, Int.ofNat 81738734188, Int.negSucc 273073886958, Int.negSucc 254297641832, Int.ofNat 69741523928, Int.ofNat 327266095367, Int.negSucc 44947405525,
    Int.ofNat 13576454597, Int.negSucc 410946962053, Int.ofNat 678658325687, Int.negSucc 370400958524, Int.ofNat 251448673496, Int.negSucc 458636784409, Int.negSucc 221228287284, Int.ofNat 900998266787,
    Int.negSucc 173041418851, Int.negSucc 625970651765, Int.ofNat 251741108093, Int.ofNat 298995371772, Int.negSucc 174878842480, Int.negSucc 125109554902, Int.ofNat 113896583296, Int.ofNat 35297858625,
    Int.negSucc 72800989079, Int.ofNat 16512552317, Int.ofNat 26357566710, Int.negSucc 25576640136, Int.ofNat 8067402450, Int.ofNat 3358928374, Int.negSucc 5645744835, Int.ofNat 3868033953,
    Int.negSucc 1855259842, Int.ofNat 699201606, Int.negSucc 217385317, Int.ofNat 57276305, Int.negSucc 13011201, Int.ofNat 2578921, Int.negSucc 449861, Int.ofNat 69500,
    Int.negSucc 9543, Int.ofNat 1159, Int.negSucc 120, Int.ofNat 9, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc3_p2 : List (List Int) := [
  [
    Int.negSucc 35670178991, Int.negSucc 8934919151, Int.ofNat 49513200819, Int.ofNat 25324396542, Int.negSucc 41590617065, Int.negSucc 43626427713, Int.ofNat 20214140127, Int.ofNat 50134395240,
    Int.ofNat 5943736821, Int.negSucc 37661486213, Int.negSucc 13692969530, Int.ofNat 39793098950, Int.ofNat 38916723068, Int.negSucc 9051416970, Int.negSucc 48407441556, Int.ofNat 5224238051,
    Int.negSucc 312193588, Int.ofNat 60368730828, Int.negSucc 97206699942, Int.ofNat 48337578174, Int.negSucc 34662012090, Int.ofNat 66350674096, Int.ofNat 35731179153, Int.negSucc 130431770594,
    Int.ofNat 19192739159, Int.ofNat 92496596912, Int.negSucc 32300854500, Int.negSucc 45622241732, Int.ofNat 23206925088, Int.ofNat 20226890072, Int.negSucc 15938966884, Int.negSucc 6676295811,
    Int.ofNat 11102021076, Int.negSucc 1884136794, Int.negSucc 4483670742, Int.ofNat 4000331800, Int.negSucc 1136540435, Int.negSucc 626443063, Int.ofNat 931991884, Int.negSucc 621644273,
    Int.ofNat 294129880, Int.negSucc 109871931, Int.ofNat 33939521, Int.negSucc 8897249, Int.ofNat 2012784, Int.negSucc 397549, Int.ofNat 69139, Int.negSucc 10654,
    Int.ofNat 1459, Int.negSucc 176, Int.ofNat 18, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2029156797, Int.ofNat 502726201, Int.negSucc 2830124217, Int.negSucc 1460767241, Int.ofNat 2351530508, Int.ofNat 2482516846, Int.negSucc 1145717255, Int.negSucc 2865340763,
    Int.negSucc 366069346, Int.ofNat 2129989830, Int.ofNat 798337861, Int.negSucc 2237215078, Int.negSucc 2214577982, Int.ofNat 495534248, Int.ofNat 2756954239, Int.negSucc 259877735,
    Int.ofNat 48949262, Int.negSucc 3483034427, Int.ofNat 5509026452, Int.negSucc 2839285774, Int.ofNat 2152337536, Int.negSucc 3869687648, Int.negSucc 1940086289, Int.ofNat 7325729250,
    Int.negSucc 1220924859, Int.negSucc 4970176534, Int.ofNat 1751330149, Int.ofNat 2385408288, Int.negSucc 1113249429, Int.negSucc 1136354177, Int.ofNat 766248108, Int.ofNat 464809457,
    Int.negSucc 615475825, Int.ofNat 53419645, Int.ofNat 289472670, Int.negSucc 233407572, Int.ofNat 56789658, Int.ofNat 44393344, Int.negSucc 58375501, Int.ofNat 37783550,
    Int.negSucc 17610979, Int.ofNat 6516999, Int.negSucc 1999882, Int.ofNat 521689, Int.negSucc 117566, Int.ofNat 23149, Int.negSucc 4016, Int.ofNat 617,
    Int.negSucc 84, Int.ofNat 10, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 710512610, Int.ofNat 199170634, Int.negSucc 943195469, Int.negSucc 469308856, Int.ofNat 844948382, Int.ofNat 890648600, Int.negSucc 361561710, Int.negSucc 954288375,
    Int.negSucc 87334048, Int.ofNat 770995258, Int.ofNat 286553319, Int.negSucc 793494889, Int.negSucc 796617026, Int.ofNat 153754476, Int.ofNat 924032645, Int.negSucc 123007446,
    Int.negSucc 64461642, Int.negSucc 1104103768, Int.ofNat 1861968777, Int.negSucc 681209208, Int.ofNat 398573469, Int.negSucc 1123270738, Int.negSucc 942715618, Int.ofNat 2647482871,
    Int.negSucc 124139015, Int.negSucc 2126855832, Int.ofNat 703363057, Int.ofNat 1044876069, Int.negSucc 616512048, Int.negSucc 363584438, Int.ofNat 378133156, Int.ofNat 69595219,
    Int.negSucc 207773315, Int.ofNat 56602047, Int.ofNat 70618654, Int.negSucc 73178110, Int.ofNat 24006763, Int.ofNat 9393381, Int.negSucc 16411354, Int.ofNat 11349612,
    Int.negSucc 5468868, Int.ofNat 2066640, Int.negSucc 643652, Int.ofNat 169784, Int.negSucc 38593, Int.ofNat 7649, Int.negSucc 1333, Int.ofNat 205,
    Int.negSucc 28, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 147749079, Int.ofNat 79828339, Int.negSucc 160427292, Int.negSucc 132883053, Int.ofNat 147642104, Int.ofNat 291121342, Int.ofNat 82373222, Int.negSucc 180628780,
    Int.negSucc 101400573, Int.ofNat 213183107, Int.ofNat 278934648, Int.negSucc 42764031, Int.negSucc 315490811, Int.negSucc 142824902, Int.ofNat 171300858, Int.ofNat 202142242,
    Int.negSucc 271738645, Int.negSucc 124265635, Int.negSucc 184167660, Int.ofNat 846729708, Int.negSucc 314364567, Int.ofNat 13561777, Int.negSucc 529215238, Int.negSucc 51813904,
    Int.ofNat 1001054854, Int.negSucc 374161911, Int.negSucc 717826792, Int.ofNat 539547809, Int.ofNat 262271629, Int.negSucc 421342324, Int.ofNat 26116241, Int.ofNat 216918106,
    Int.negSucc 126902032, Int.negSucc 34749983, Int.ofNat 84932672, Int.negSucc 47666606, Int.ofNat 3171197, Int.ofNat 15068426, Int.negSucc 14129757, Int.ofNat 8015715,
    Int.negSucc 3422488, Int.ofNat 1182408, Int.negSucc 342462, Int.ofNat 84908, Int.negSucc 18271, Int.ofNat 3447, Int.negSucc 575, Int.ofNat 85,
    Int.negSucc 11, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 326748379, Int.ofNat 77107038, Int.negSucc 456617570, Int.negSucc 224999644, Int.ofNat 385653914, Int.ofNat 384709522, Int.negSucc 206298840, Int.negSucc 459324497,
    Int.negSucc 40864717, Int.ofNat 337296132, Int.ofNat 93347765, Int.negSucc 381764745, Int.negSucc 334529990, Int.ofNat 106747046, Int.ofNat 443457854, Int.negSucc 82603860,
    Int.ofNat 40595231, Int.negSucc 565389786, Int.ofNat 973239663, Int.negSucc 583512886, Int.ofNat 370990982, Int.negSucc 638044203, Int.negSucc 286456364, Int.ofNat 1287050266,
    Int.negSucc 328296359, Int.negSucc 857612235, Int.ofNat 431599742, Int.ofNat 359917360, Int.negSucc 270317992, Int.negSucc 125282409, Int.ofNat 147317014, Int.ofNat 30722894,
    Int.negSucc 85707193, Int.ofNat 21612458, Int.ofNat 31242358, Int.negSucc 31400067, Int.ofNat 10124921, Int.ofNat 4146687, Int.negSucc 7109595, Int.ofNat 4914037,
    Int.negSucc 2372622, Int.ofNat 899069, Int.negSucc 280832, Int.ofNat 74297, Int.negSucc 16939, Int.ofNat 3368, Int.negSucc 589, Int.ofNat 91,
    Int.negSucc 12, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 581091886, Int.negSucc 153362065, Int.ofNat 786536834, Int.ofNat 388891722, Int.negSucc 690460783, Int.negSucc 711598035, Int.ofNat 324053869, Int.ofNat 794402242,
    Int.ofNat 69603682, Int.negSucc 620872529, Int.negSucc 206861207, Int.ofNat 663894540, Int.ofNat 630744605, Int.negSucc 153277399, Int.negSucc 770134623, Int.ofNat 120994560,
    Int.ofNat 10934251, Int.ofNat 937034347, Int.negSucc 1602308667, Int.ofNat 725138817, Int.negSucc 429342668, Int.ofNat 990995657, Int.ofNat 679834638, Int.negSucc 2218710840,
    Int.ofNat 259476677, Int.ofNat 1697957599, Int.negSucc 648078966, Int.negSucc 812844039, Int.ofNat 521488578, Int.ofNat 280560750, Int.negSucc 315758382, Int.negSucc 45975250,
    Int.ofNat 169019567, Int.negSucc 52539315, Int.negSucc 52145288, Int.ofNat 58092976, Int.negSucc 20550823, Int.negSucc 6150415, Int.ofNat 12323940, Int.negSucc 8731126,
    Int.ofNat 4256146, Int.negSucc 1620211, Int.ofNat 507281, Int.negSucc 134360, Int.ofNat 30644, Int.negSucc 6092, Int.ofNat 1064, Int.negSucc 164,
    Int.ofNat 22, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 591939000, Int.negSucc 205519287, Int.ofNat 742289852, Int.ofNat 409981794, Int.negSucc 686290133, Int.negSucc 839739883, Int.ofNat 155142527, Int.ofNat 767220348,
    Int.ofNat 132746225, Int.negSucc 696709820, Int.negSucc 430216175, Int.ofNat 560548900, Int.ofNat 800357769, Int.ofNat 26159544, Int.negSucc 743072299, Int.negSucc 85193655,
    Int.ofNat 305084488, Int.ofNat 794034704, Int.negSucc 1036688040, Int.negSucc 387468356, Int.ofNat 126960574, Int.ofNat 652252539, Int.ofNat 1150455962, Int.negSucc 1707754195,
    Int.negSucc 893191051, Int.ofNat 1849356811, Int.ofNat 144706008, Int.negSucc 1243388337, Int.ofNat 256211337, Int.ofNat 606914424, Int.negSucc 320976121, Int.negSucc 201036611,
    Int.ofNat 249729530, Int.negSucc 25227651, Int.negSucc 107619668, Int.ofNat 86862679, Int.negSucc 20959081, Int.negSucc 16317383, Int.ofNat 21210322, Int.negSucc 13572526,
    Int.ofNat 6254038, Int.negSucc 2288845, Int.ofNat 695083, Int.negSucc 179529, Int.ofNat 40068, Int.negSucc 7814, Int.ofNat 1343, Int.negSucc 204,
    Int.ofNat 27, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 997839625, Int.ofNat 277517695, Int.negSucc 1318400281, Int.negSucc 634487461, Int.ofNat 1203566249, Int.ofNat 1230082540, Int.negSucc 539021109, Int.negSucc 1329866121,
    Int.negSucc 83559230, Int.ofNat 1081213465, Int.ofNat 344674162, Int.negSucc 1156744318, Int.negSucc 1088216431, Int.ofNat 261820324, Int.ofNat 1294427088, Int.negSucc 247498342,
    Int.negSucc 61365330, Int.negSucc 1531456834, Int.ofNat 2742709249, Int.negSucc 1083450108, Int.ofNat 501707676, Int.negSucc 1548535197, Int.negSucc 1337188431, Int.ofNat 3913115538,
    Int.negSucc 290817728, Int.negSucc 3210478943, Int.ofNat 1238227922, Int.ofNat 1535154082, Int.negSucc 1093436851, Int.negSucc 435704492, Int.ofNat 631512185, Int.negSucc 5143222,
    Int.negSucc 280225544, Int.ofNat 123201879, Int.ofNat 61196948, Int.negSucc 91244525, Int.ofNat 38782504, Int.ofNat 4841729, Int.negSucc 17298872, Int.ofNat 13151600,
    Int.negSucc 6614279, Int.ofNat 2565089, Int.negSucc 813363, Int.ofNat 217452, Int.negSucc 49952, Int.ofNat 9986, Int.negSucc 1753, Int.ofNat 271,
    Int.negSucc 37, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc3_p3 : List (List Int) := [
  [
    Int.ofNat 224642454, Int.ofNat 118086862, Int.negSucc 245934452, Int.negSucc 193040383, Int.ofNat 232643457, Int.ofNat 430120787, Int.ofNat 103204465, Int.negSucc 275548639,
    Int.negSucc 135932620, Int.ofNat 324010148, Int.ofNat 392665653, Int.negSucc 90664644, Int.negSucc 463791415, Int.negSucc 186995195, Int.ofNat 267105544, Int.ofNat 269963568,
    Int.negSucc 399801288, Int.negSucc 184326156, Int.negSucc 209718986, Int.ofNat 1216048550, Int.negSucc 506852730, Int.ofNat 25178664, Int.negSucc 795148277, Int.ofNat 17396296,
    Int.ofNat 1476054399, Int.negSucc 703581472, Int.negSucc 981488147, Int.ofNat 900211090, Int.ofNat 268195175, Int.negSucc 629219243, Int.ofNat 119414516, Int.ofNat 272879658,
    Int.negSucc 198598731, Int.negSucc 19542769, Int.ofNat 105792143, Int.negSucc 67487567, Int.ofNat 9549709, Int.ofNat 17051272, Int.negSucc 17734490, Int.ofNat 10440703,
    Int.negSucc 4553868, Int.ofNat 1596562, Int.negSucc 467597, Int.ofNat 116975, Int.negSucc 25360, Int.ofNat 4816, Int.negSucc 808, Int.ofNat 121,
    Int.negSucc 16, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 834430626, Int.negSucc 254437770, Int.ofNat 1077167240, Int.ofNat 536616300, Int.negSucc 1001121201, Int.negSucc 1081175479, Int.ofNat 375090508, Int.ofNat 1096030777,
    Int.ofNat 94916607, Int.negSucc 938570280, Int.negSucc 386428704, Int.ofNat 922784378, Int.ofNat 984983803, Int.negSucc 144064727, Int.negSucc 1071511641, Int.ofNat 115078143,
    Int.ofNat 200952403, Int.ofNat 1198467498, Int.negSucc 2019426910, Int.ofNat 354190896, Int.negSucc 108381804, Int.ofNat 1113699128, Int.ofNat 1340026242, Int.negSucc 3026159037,
    Int.negSucc 356146482, Int.ofNat 2833839160, Int.negSucc 649864322, Int.negSucc 1583782339, Int.ofNat 847756337, Int.ofNat 552315851, Int.negSucc 593425191, Int.negSucc 44511780,
    Int.ofNat 288552012, Int.negSucc 114739743, Int.negSucc 64637842, Int.ofNat 89218715, Int.negSucc 36755201, Int.negSucc 4966276, Int.ofNat 16414318, Int.negSucc 12296405,
    Int.ofNat 6121494, Int.negSucc 2354526, Int.ofNat 741386, Int.negSucc 196990, Int.ofNat 44999, Int.negSucc 8949, Int.ofNat 1564, Int.negSucc 241,
    Int.ofNat 33, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 77128645, Int.negSucc 9898124, Int.negSucc 122134233, Int.negSucc 648160, Int.ofNat 126615373, Int.negSucc 4766647, Int.negSucc 185462607, Int.negSucc 103829847,
    Int.ofNat 88154722, Int.ofNat 35561322, Int.negSucc 190528722, Int.negSucc 210969433, Int.ofNat 61433935, Int.ofNat 185320325, Int.ofNat 103946993, Int.negSucc 256144600,
    Int.ofNat 237750160, Int.negSucc 193148006, Int.ofNat 766545213, Int.negSucc 999928229, Int.ofNat 356310294, Int.negSucc 305835238, Int.ofNat 156544575, Int.ofNat 930073805,
    Int.negSucc 997954975, Int.negSucc 386240865, Int.ofNat 1001588561, Int.negSucc 198865300, Int.negSucc 515857174, Int.ofNat 346370031, Int.ofNat 100743670, Int.negSucc 221239539,
    Int.ofNat 74842928, Int.ofNat 54926122, Int.negSucc 69320591, Int.ofNat 28353175, Int.ofNat 3812805, Int.negSucc 12759903, Int.ofNat 9616172, Int.negSucc 4804454,
    Int.ofNat 1849682, Int.negSucc 581242, Int.ofNat 153579, Int.negSucc 34729, Int.ofNat 6799, Int.negSucc 1163, Int.ofNat 175, Int.negSucc 24,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 460695302, Int.ofNat 151459286, Int.negSucc 589711303, Int.negSucc 315552341, Int.ofNat 541218409, Int.ofNat 633890613, Int.negSucc 157296022, Int.negSucc 608510963,
    Int.negSucc 86904413, Int.ofNat 539185196, Int.ofNat 293340749, Int.negSucc 469509853, Int.negSucc 600029715, Int.ofNat 24144012, Int.ofNat 597202036, Int.ofNat 24185373,
    Int.negSucc 210895925, Int.negSucc 630587291, Int.ofNat 906811071, Int.ofNat 166900008, Int.negSucc 87736603, Int.negSucc 538731428, Int.negSucc 838831148, Int.ofNat 1436642035,
    Int.ofNat 605854256, Int.negSucc 1569688592, Int.ofNat 2176897, Int.ofNat 1067862604, Int.negSucc 341868815, Int.negSucc 479039639, Int.ofNat 352579594, Int.ofNat 94738511,
    Int.negSucc 209543441, Int.ofNat 63063883, Int.ofNat 56152251, Int.negSucc 63035805, Int.ofNat 23002688, Int.ofNat 5193516, Int.negSucc 11844621, Int.ofNat 8425252,
    Int.negSucc 4080867, Int.ofNat 1539954, Int.negSucc 477735, Int.ofNat 125380, Int.negSucc 28338, Int.ofNat 5584, Int.negSucc 968, Int.ofNat 148,
    Int.negSucc 20, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 151083041, Int.negSucc 32479130, Int.ofNat 202320678, Int.ofNat 70636555, Int.negSucc 200397121, Int.negSucc 149081214, Int.ofNat 136981061, Int.ofNat 197253296,
    Int.negSucc 33223125, Int.negSucc 151396701, Int.ofNat 35606913, Int.ofNat 231231941, Int.ofNat 111161654, Int.negSucc 109174430, Int.negSucc 197483499, Int.ofNat 139473477,
    Int.negSucc 66286821, Int.ofNat 239916119, Int.negSucc 627582623, Int.ofNat 463376044, Int.negSucc 117679946, Int.ofNat 264947013, Int.ofNat 142876041, Int.negSucc 860414118,
    Int.ofNat 345322309, Int.ofNat 660564507, Int.negSucc 551495740, Int.negSucc 210583515, Int.ofNat 411268535, Int.negSucc 62667352, Int.negSucc 177421828, Int.ofNat 117441647,
    Int.ofNat 15706710, Int.negSucc 59320613, Int.ofNat 32707679, Int.negSucc 1401312, Int.negSucc 9778923, Int.ofNat 7958268, Int.negSucc 3738350, Int.ofNat 1192679,
    Int.negSucc 243154, Int.ofNat 11897, Int.ofNat 14229, Int.negSucc 7406, Int.ofNat 2353, Int.negSucc 576, Int.ofNat 116, Int.negSucc 19,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 188950418, Int.negSucc 66961498, Int.ofNat 242343198, Int.ofNat 145391716, Int.negSucc 211764214, Int.negSucc 281118426, Int.ofNat 35094905, Int.ofNat 254719109,
    Int.ofNat 62291849, Int.negSucc 229746358, Int.negSucc 170557904, Int.ofNat 163001632, Int.ofNat 278031150, Int.ofNat 26630001, Int.negSucc 248633607, Int.negSucc 69069403,
    Int.ofNat 134787831, Int.ofNat 253537121, Int.negSucc 248876990, Int.negSucc 250124163, Int.ofNat 72580189, Int.ofNat 202246087, Int.ofNat 376558922, Int.negSucc 432826558,
    Int.negSucc 445573552, Int.ofNat 570418019, Int.ofNat 222068038, Int.negSucc 491177439, Int.ofNat 14887961, Int.ofNat 290073473, Int.negSucc 121282144, Int.negSucc 100635588,
    Int.ofNat 109711731, Int.negSucc 11383336, Int.negSucc 43636913, Int.ofNat 35110650, Int.negSucc 8849621, Int.negSucc 5839668, Int.ofNat 7845385, Int.negSucc 5017707,
    Int.ofNat 2300946, Int.negSucc 837206, Int.ofNat 252718, Int.negSucc 64884, Int.ofNat 14398, Int.negSucc 2793, Int.ofNat 478, Int.negSucc 72,
    Int.ofNat 9, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 120142653, Int.ofNat 33470094, Int.negSucc 158667287, Int.negSucc 73613817, Int.ofNat 148304618, Int.ofNat 146809274, Int.negSucc 69822859, Int.negSucc 160792612,
    Int.negSucc 4080353, Int.ofNat 134000218, Int.ofNat 35534009, Int.negSucc 148688648, Int.negSucc 130922971, Int.ofNat 40820200, Int.ofNat 160625253, Int.negSucc 38582595,
    Int.negSucc 17086557, Int.negSucc 174913588, Int.ofNat 337978025, Int.negSucc 109617250, Int.ofNat 12935938, Int.negSucc 168017079, Int.negSucc 174816024, Int.ofNat 492286955,
    Int.ofNat 9902085, Int.negSucc 476648774, Int.ofNat 157756934, Int.ofNat 271095002, Int.negSucc 194755112, Int.negSucc 75093407, Int.ofNat 131958475, Int.negSucc 25447384,
    Int.negSucc 45956640, Int.ofNat 36254717, Int.negSucc 4177006, Int.negSucc 10131523, Int.ofNat 8176102, Int.negSucc 2765181, Int.negSucc 150218, Int.ofNat 742013,
    Int.negSucc 499377, Int.ofNat 220855, Int.negSucc 75596, Int.ofNat 21257, Int.negSucc 5061, Int.ofNat 1039, Int.negSucc 186, Int.ofNat 29,
    Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 51387901, Int.ofNat 21096544, Int.negSucc 64792718, Int.negSucc 47069541, Int.ofNat 51853330, Int.ofNat 87497112, Int.ofNat 7597574, Int.negSucc 69933432,
    Int.negSucc 30990816, Int.ofNat 65378548, Int.ofNat 72757225, Int.negSucc 26408297, Int.negSucc 91095187, Int.negSucc 29202229, Int.ofNat 65872346, Int.ofNat 49511780,
    Int.negSucc 56792610, Int.negSucc 67792522, Int.ofNat 4947631, Int.ofNat 151410541, Int.negSucc 24284407, Int.negSucc 48453985, Int.negSucc 118482489, Int.ofNat 37396441,
    Int.ofNat 199959542, Int.negSucc 89202236, Int.negSucc 165440978, Int.ofNat 123160354, Int.ofNat 77713021, Int.negSucc 110558772, Int.negSucc 1360653, Int.ofNat 65213535,
    Int.negSucc 34822666, Int.negSucc 12754688, Int.ofNat 26056866, Int.negSucc 14008037, Int.ofNat 581296, Int.ofNat 4730393, Int.negSucc 4326467, Int.ofNat 2437130,
    Int.negSucc 1038545, Int.ofNat 358916, Int.negSucc 104113, Int.ofNat 25873, Int.negSucc 5584, Int.ofNat 1057, Int.negSucc 177, Int.ofNat 26,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc3_p4 : List (List Int) := [
  [
    Int.negSucc 71996937, Int.negSucc 22979018, Int.ofNat 94249566, Int.ofNat 51930275, Int.negSucc 83266734, Int.negSucc 99371257, Int.ofNat 24819545, Int.ofNat 97592609,
    Int.ofNat 16566189, Int.negSucc 84011606, Int.negSucc 48247464, Int.ofNat 71798363, Int.ofNat 94861663, Int.negSucc 3040921, Int.negSucc 95717311, Int.negSucc 8215440,
    Int.ofNat 33222520, Int.ofNat 102488644, Int.negSucc 137453573, Int.negSucc 25610811, Int.ofNat 4326736, Int.ofNat 91609548, Int.ofNat 122819265, Int.negSucc 212725466,
    Int.negSucc 97453477, Int.ofNat 230917000, Int.ofNat 16943775, Int.negSucc 167824640, Int.ofNat 40588998, Int.ofNat 83992390, Int.negSucc 53192607, Int.negSucc 20813990,
    Int.ofNat 35521807, Int.negSucc 8955360, Int.negSucc 10513546, Int.ofNat 10738504, Int.negSucc 3650068, Int.negSucc 1053339, Int.ofNat 2064606, Int.negSucc 1431600,
    Int.ofNat 684561, Int.negSucc 256149, Int.ofNat 78965, Int.negSucc 20620, Int.ofNat 4641, Int.negSucc 911, Int.ofNat 157, Int.negSucc 24,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6931293, Int.ofNat 294717, Int.negSucc 10435259, Int.negSucc 1417780, Int.ofNat 11015503, Int.ofNat 3190289, Int.negSucc 12615881, Int.negSucc 9881071,
    Int.ofNat 5759310, Int.ofNat 6423288, Int.negSucc 10096702, Int.negSucc 17105928, Int.negSucc 467894, Int.ofNat 13126610, Int.ofNat 11186555, Int.negSucc 15881705,
    Int.ofNat 8179656, Int.negSucc 11612694, Int.ofNat 48613801, Int.negSucc 45748382, Int.ofNat 4058257, Int.negSucc 14635312, Int.negSucc 26775, Int.ofNat 63939738,
    Int.negSucc 34340281, Int.negSucc 58409418, Int.ofNat 54025235, Int.ofNat 25059825, Int.negSucc 49070725, Int.ofNat 6625592, Int.ofNat 26132812, Int.negSucc 18750757,
    Int.negSucc 1810873, Int.ofNat 10425407, Int.negSucc 7009719, Int.ofNat 1290508, Int.ofNat 1537091, Int.negSucc 1746807, Int.ofNat 1064013, Int.negSucc 473220,
    Int.ofNat 167609, Int.negSucc 49184, Int.ofNat 12224, Int.negSucc 2608, Int.ofNat 482, Int.negSucc 77, Int.ofNat 10, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 27323323, Int.ofNat 9861426, Int.negSucc 34837244, Int.negSucc 21711073, Int.ofNat 29791778, Int.ofNat 41393932, Int.negSucc 3287712, Int.negSucc 36528647,
    Int.negSucc 10599836, Int.ofNat 32620789, Int.ofNat 26869972, Int.negSucc 21005662, Int.negSucc 40852775, Int.negSucc 6648216, Int.ofNat 34734313, Int.ofNat 12788778,
    Int.negSucc 18480896, Int.negSucc 38166309, Int.ofNat 31897935, Int.ofNat 35940276, Int.negSucc 2067156, Int.negSucc 31990799, Int.negSucc 53131675, Int.ofNat 55644446,
    Int.ofNat 58958163, Int.negSucc 62762230, Int.negSucc 37287149, Int.ofNat 53388299, Int.ofNat 13083542, Int.negSucc 38189224, Int.ofNat 5030451, Int.ofNat 20732258,
    Int.negSucc 13451424, Int.negSucc 3255833, Int.ofNat 9111738, Int.negSucc 5380741, Int.ofNat 496417, Int.ofNat 1633194, Int.negSucc 1601299, Int.ofNat 932510,
    Int.negSucc 406839, Int.ofNat 143302, Int.negSucc 42254, Int.ofNat 10655, Int.negSucc 2330, Int.ofNat 446, Int.negSucc 75, Int.ofNat 11,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17781937, Int.negSucc 5730352, Int.ofNat 23187231, Int.ofNat 12891241, Int.negSucc 20448018, Int.negSucc 24686827, Int.ofNat 5784917, Int.ofNat 23991477,
    Int.ofNat 4313077, Int.negSucc 20666086, Int.negSucc 12287326, Int.ofNat 17305840, Int.ofNat 23549954, Int.negSucc 253137, Int.negSucc 23375607, Int.negSucc 2456743,
    Int.ofNat 8090909, Int.ofNat 25452473, Int.negSucc 33216437, Int.negSucc 6534985, Int.negSucc 47487, Int.ofNat 22862665, Int.ofNat 30377809, Int.negSucc 51487748,
    Int.negSucc 23329085, Int.ofNat 54009798, Int.ofNat 4876471, Int.negSucc 38527091, Int.ofNat 7647436, Int.ofNat 19987252, Int.negSucc 11055766, Int.negSucc 6097407,
    Int.ofNat 8323166, Int.negSucc 1393109, Int.negSucc 3047452, Int.ofNat 2691256, Int.negSucc 767536, Int.negSucc 391057, Int.ofNat 586512, Int.negSucc 387290,
    Int.ofNat 181083, Int.negSucc 66851, Int.ofNat 20420, Int.negSucc 5296, Int.ofNat 1186, Int.negSucc 231, Int.ofNat 39, Int.negSucc 6,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 445624, Int.negSucc 213649, Int.negSucc 904405, Int.ofNat 227599, Int.ofNat 1032278, Int.negSucc 483160, Int.negSucc 1998287, Int.negSucc 806672,
    Int.ofNat 1132549, Int.ofNat 294772, Int.negSucc 2221520, Int.negSucc 2287208, Int.ofNat 845978, Int.ofNat 2346267, Int.ofNat 1118676, Int.negSucc 2762591,
    Int.ofNat 1547340, Int.negSucc 929216, Int.ofNat 6844546, Int.negSucc 7707535, Int.ofNat 275515, Int.negSucc 1542776, Int.ofNat 1357022, Int.ofNat 8608510,
    Int.negSucc 5917750, Int.negSucc 8624008, Int.ofNat 8803791, Int.ofNat 4170733, Int.negSucc 8553582, Int.ofNat 1184089, Int.ofNat 4851273, Int.negSucc 3605775,
    Int.negSucc 287642, Int.ofNat 2038706, Int.negSucc 1439093, Int.ofNat 307424, Int.ofNat 291184, Int.negSucc 359420, Int.ofNat 228690, Int.negSucc 105776,
    Int.ofNat 38999, Int.negSucc 11949, Int.ofNat 3115, Int.negSucc 701, Int.ofNat 137, Int.negSucc 23, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5911616, Int.ofNat 2185211, Int.negSucc 7421627, Int.negSucc 4649946, Int.ofNat 6423139, Int.ofNat 9023910, Int.negSucc 516045, Int.negSucc 7762695,
    Int.negSucc 2319525, Int.ofNat 7019182, Int.ofNat 5938523, Int.negSucc 4361331, Int.negSucc 8868718, Int.negSucc 1686827, Int.ofNat 7293886, Int.ofNat 2858596,
    Int.negSucc 3923541, Int.negSucc 8210974, Int.ofNat 6641414, Int.ofNat 7892581, Int.negSucc 124868, Int.negSucc 6820100, Int.negSucc 11777100, Int.ofNat 11842410,
    Int.ofNat 12246569, Int.negSucc 12372562, Int.negSucc 7888224, Int.ofNat 9908029, Int.ofNat 3726924, Int.negSucc 7551511, Int.ofNat 3671, Int.ofNat 4818941,
    Int.negSucc 2573472, Int.negSucc 1125888, Int.ofNat 2163460, Int.negSucc 1157077, Int.ofNat 31939, Int.ofNat 417563, Int.negSucc 381695, Int.ofNat 216590,
    Int.negSucc 93117, Int.ofNat 32477, Int.negSucc 9507, Int.ofNat 2384, Int.negSucc 519, Int.ofNat 99, Int.negSucc 16, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4195584, Int.negSucc 1476010, Int.ofNat 5325252, Int.ofNat 3156524, Int.negSucc 4687514, Int.negSucc 6155375, Int.ofNat 783708, Int.ofNat 5539332,
    Int.ofNat 1342348, Int.negSucc 4938583, Int.negSucc 3627731, Int.ofNat 3530714, Int.ofNat 5967130, Int.ofNat 659241, Int.negSucc 5285547, Int.negSucc 1359055,
    Int.ofNat 2405731, Int.ofNat 5853843, Int.negSucc 6090623, Int.negSucc 3878989, Int.ofNat 151504, Int.ofNat 4983045, Int.ofNat 7959725, Int.negSucc 10140152,
    Int.negSucc 7283506, Int.ofNat 10612426, Int.ofNat 3484631, Int.negSucc 7851067, Int.negSucc 615971, Int.ofNat 4952809, Int.negSucc 1106252, Int.negSucc 2511035,
    Int.ofNat 1841397, Int.ofNat 319153, Int.negSucc 1171484, Int.ofNat 730716, Int.negSucc 87395, Int.negSucc 208195, Int.ofNat 212777, Int.negSucc 126150,
    Int.ofNat 55696, Int.negSucc 19799, Int.ofNat 5882, Int.negSucc 1493, Int.ofNat 328, Int.negSucc 63, Int.ofNat 10, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1269943, Int.ofNat 433115, Int.negSucc 1620008, Int.negSucc 917878, Int.ofNat 1452609, Int.ofNat 1811001, Int.negSucc 328519, Int.negSucc 1680019,
    Int.negSucc 330591, Int.ofNat 1493732, Int.ofNat 967244, Int.negSucc 1174596, Int.negSucc 1739565, Int.negSucc 74864, Int.ofNat 1626532, Int.ofNat 255861,
    Int.negSucc 670649, Int.negSucc 1753594, Int.ofNat 2136846, Int.ofNat 872326, Int.negSucc 160075, Int.negSucc 1491221, Int.negSucc 2368527, Int.ofNat 3469680,
    Int.ofNat 2004381, Int.negSucc 3762535, Int.negSucc 593969, Int.ofNat 2695795, Int.negSucc 350915, Int.negSucc 1446310, Int.ofNat 659081, Int.ofNat 525251,
    Int.negSucc 578545, Int.ofNat 39164, Int.ofNat 258654, Int.negSucc 200336, Int.ofNat 45629, Int.ofNat 39040, Int.negSucc 49019, Int.ofNat 31003,
    Int.negSucc 14184, Int.ofNat 5163, Int.negSucc 1561, Int.ofNat 401, Int.negSucc 89, Int.ofNat 17, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc3_p5 : List (List Int) := [
  [
    Int.ofNat 167093, Int.ofNat 69717, Int.negSucc 202917, Int.negSucc 149564, Int.ofNat 163304, Int.ofNat 282714, Int.ofNat 36661, Int.negSucc 214018,
    Int.negSucc 105307, Int.ofNat 196654, Int.ofNat 237019, Int.negSucc 63638, Int.negSucc 284029, Int.negSucc 118089, Int.ofNat 185922, Int.ofNat 162171,
    Int.negSucc 133809, Int.negSucc 243119, Int.ofNat 35094, Int.ofNat 366414, Int.ofNat 76776, Int.negSucc 204927, Int.negSucc 355128, Int.ofNat 126701,
    Int.ofNat 415799, Int.negSucc 19265, Int.negSucc 446782, Int.ofNat 52893, Int.ofNat 412365, Int.negSucc 213631, Int.negSucc 204955, Int.ofNat 267956,
    Int.negSucc 49715, Int.negSucc 116178, Int.ofNat 116866, Int.negSucc 43012, Int.negSucc 11577, Int.ofNat 26293, Int.negSucc 19862, Int.ofNat 10295,
    Int.negSucc 4170, Int.ofNat 1390, Int.negSucc 392, Int.ofNat 95, Int.negSucc 20, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 410918, Int.negSucc 154364, Int.ofNat 510355, Int.ofNat 319988, Int.negSucc 446588, Int.negSucc 630022, Int.ofNat 28319, Int.ofNat 533136,
    Int.ofNat 160378, Int.negSucc 487391, Int.negSucc 416621, Int.ofNat 297731, Int.ofNat 617830, Int.ofNat 125805, Int.negSucc 498143, Int.negSucc 199963,
    Int.ofNat 272496, Int.ofNat 565244, Int.negSucc 452072, Int.negSucc 561260, Int.ofNat 9816, Int.ofNat 462862, Int.ofNat 836792, Int.negSucc 821277,
    Int.negSucc 842499, Int.ofNat 834016, Int.ofNat 536620, Int.negSucc 640533, Int.negSucc 279650, Int.ofNat 498901, Int.ofNat 31865, Int.negSucc 342142,
    Int.ofNat 167096, Int.ofNat 90844, Int.negSucc 155487, Int.ofNat 79788, Int.ofNat 148, Int.negSucc 30911, Int.ofNat 27533, Int.negSucc 15467,
    Int.ofNat 6611, Int.negSucc 2296, Int.ofNat 670, Int.negSucc 167, Int.ofNat 36, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 259875, Int.ofNat 99571, Int.negSucc 319689, Int.negSucc 200385, Int.ofNat 283745, Int.ofNat 401404, Int.negSucc 13909, Int.negSucc 334615,
    Int.negSucc 99705, Int.ofNat 311573, Int.ofNat 266978, Int.negSucc 188599, Int.negSucc 394938, Int.negSucc 81845, Int.ofNat 313854, Int.ofNat 127538,
    Int.negSucc 184312, Int.negSucc 347219, Int.ofNat 272433, Int.ofNat 396589, Int.negSucc 44084, Int.negSucc 271532, Int.negSucc 552566, Int.ofNat 515895,
    Int.ofNat 581084, Int.negSucc 567925, Int.negSucc 351370, Int.ofNat 444484, Int.ofNat 157984, Int.negSucc 327192, Int.negSucc 1477, Int.ofNat 209813,
    Int.negSucc 110282, Int.negSucc 51066, Int.ofNat 95369, Int.negSucc 50525, Int.ofNat 976, Int.ofNat 18665, Int.negSucc 16947, Int.ofNat 9594,
    Int.negSucc 4119, Int.ofNat 1435, Int.negSucc 419, Int.ofNat 105, Int.negSucc 22, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 109735, Int.negSucc 43953, Int.ofNat 132543, Int.ofNat 84898, Int.negSucc 119211, Int.negSucc 173750, Int.negSucc 828, Int.ofNat 139382,
    Int.ofNat 44248, Int.negSucc 133799, Int.negSucc 120772, Int.ofNat 75163, Int.ofNat 172446, Int.ofNat 41597, Int.negSucc 130469, Int.negSucc 61337,
    Int.ofNat 88201, Int.ofNat 140593, Int.negSucc 93305, Int.negSucc 208127, Int.ofNat 38570, Int.ofNat 101311, Int.ofNat 250708, Int.negSucc 198115,
    Int.negSucc 285685, Int.ofNat 242151, Int.ofNat 176120, Int.negSucc 199046, Int.negSucc 77936, Int.ofNat 147773, Int.ofNat 2878, Int.negSucc 94581,
    Int.ofNat 48513, Int.ofNat 23438, Int.negSucc 42560, Int.ofNat 22275, Int.negSucc 249, Int.negSucc 8368, Int.ofNat 7532, Int.negSucc 4245,
    Int.ofNat 1817, Int.negSucc 631, Int.ofNat 184, Int.negSucc 46, Int.ofNat 10, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 35111, Int.ofNat 15121, Int.negSucc 41100, Int.negSucc 27504, Int.ofNat 37659, Int.ofNat 58063, Int.ofNat 4200, Int.negSucc 43593,
    Int.negSucc 15655, Int.ofNat 43978, Int.ofNat 43475, Int.negSucc 21196, Int.negSucc 58463, Int.negSucc 17585, Int.ofNat 40550, Int.ofNat 24297,
    Int.negSucc 33905, Int.negSucc 41949, Int.ofNat 17088, Int.ofNat 89243, Int.negSucc 22145, Int.negSucc 25573, Int.negSucc 89439, Int.ofNat 51118,
    Int.ofNat 113394, Int.negSucc 75962, Int.negSucc 73114, Int.ofNat 68049, Int.ofNat 33450, Int.negSucc 52579, Int.negSucc 3683, Int.ofNat 34546,
    Int.negSucc 16442, Int.negSucc 9140, Int.ofNat 15284, Int.negSucc 7721, Int.negSucc 97, Int.ofNat 3049, Int.negSucc 2682, Int.ofNat 1495,
    Int.negSucc 635, Int.ofNat 219, Int.negSucc 63, Int.ofNat 15, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8720, Int.negSucc 4232, Int.ofNat 9625, Int.ofNat 7009, Int.negSucc 9116, Int.negSucc 15550, Int.negSucc 2846, Int.ofNat 10383,
    Int.ofNat 4604, Int.negSucc 11442, Int.negSucc 13028, Int.ofNat 3930, Int.ofNat 16023, Int.ofNat 6344, Int.negSucc 9528, Int.negSucc 8211,
    Int.ofNat 10983, Int.ofNat 9086, Int.ofNat 1613, Int.negSucc 32415, Int.ofNat 9777, Int.ofNat 3331, Int.ofNat 26324, Int.negSucc 6982,
    Int.negSucc 38064, Int.ofNat 17843, Int.ofNat 25916, Int.negSucc 18655, Int.negSucc 12432, Int.ofNat 15462, Int.ofNat 2337, Int.negSucc 10634,
    Int.ofNat 4485, Int.ofNat 3081, Int.negSucc 4597, Int.ofNat 2196, Int.ofNat 114, Int.negSucc 937, Int.ofNat 796, Int.negSucc 436,
    Int.ofNat 183, Int.negSucc 62, Int.ofNat 18, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1609, Int.ofNat 975, Int.negSucc 1540, Int.negSucc 1369, Int.ofNat 1583, Int.ofNat 3331, Int.ofNat 1262, Int.negSucc 1736,
    Int.negSucc 1146, Int.ofNat 2322, Int.ofNat 3318, Int.negSucc 176, Int.negSucc 3570, Int.negSucc 1980, Int.ofNat 1537, Int.ofNat 2410,
    Int.negSucc 3069, Int.negSucc 1139, Int.negSucc 2693, Int.ofNat 10157, Int.negSucc 3527, Int.ofNat 605, Int.negSucc 6524, Int.negSucc 1059,
    Int.ofNat 11053, Int.negSucc 2835, Int.negSucc 7965, Int.ofNat 4133, Int.ofNat 4007, Int.negSucc 3835, Int.negSucc 1029, Int.ofNat 2812,
    Int.negSucc 990, Int.negSucc 906, Int.ofNat 1179, Int.negSucc 519, Int.negSucc 58, Int.ofNat 247, Int.negSucc 200, Int.ofNat 107,
    Int.negSucc 44, Int.ofNat 14, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 170, Int.negSucc 182, Int.ofNat 67, Int.ofNat 176, Int.negSucc 127, Int.negSucc 541, Int.negSucc 434, Int.ofNat 111,
    Int.ofNat 242, Int.negSucc 332, Int.negSucc 724, Int.negSucc 204, Int.ofNat 629, Int.ofNat 540, Int.negSucc 73, Int.negSucc 620,
    Int.ofNat 750, Int.negSucc 97, Int.ofNat 1261, Int.negSucc 2776, Int.ofNat 1073, Int.negSucc 559, Int.ofNat 1369, Int.ofNat 1069,
    Int.negSucc 2812, Int.ofNat 111, Int.ofNat 2142, Int.negSucc 718, Int.negSucc 1125, Int.ofNat 807, Int.ofNat 354, Int.negSucc 645,
    Int.ofNat 171, Int.ofNat 234, Int.negSucc 260, Int.ofNat 101, Int.ofNat 21, Int.negSucc 56, Int.ofNat 43, Int.negSucc 22,
    Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc3_p6 : List (List Int) := [
  [
    Int.negSucc 15, Int.ofNat 26, Int.ofNat 58, Int.negSucc 0, Int.negSucc 33, Int.ofNat 52, Int.ofNat 123, Int.ofNat 49,
    Int.negSucc 43, Int.ofNat 16, Int.ofNat 135, Int.ofNat 102, Int.negSucc 78, Int.negSucc 129, Int.negSucc 55, Int.ofNat 141,
    Int.negSucc 161, Int.ofNat 109, Int.negSucc 413, Int.ofNat 667, Int.negSucc 280, Int.ofNat 217, Int.negSucc 241, Int.negSucc 421,
    Int.ofNat 631, Int.ofNat 113, Int.negSucc 507, Int.ofNat 85, Int.ofNat 276, Int.negSucc 143, Int.negSucc 100, Int.ofNat 129,
    Int.negSucc 20, Int.negSucc 53, Int.ofNat 49, Int.negSucc 16, Int.negSucc 6, Int.ofNat 11, Int.negSucc 7, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 13, Int.negSucc 2, Int.negSucc 26, Int.negSucc 7, Int.ofNat 19, Int.ofNat 3, Int.negSucc 29, Int.negSucc 24,
    Int.ofNat 6, Int.ofNat 8, Int.negSucc 21, Int.negSucc 31, Int.ofNat 2, Int.ofNat 27, Int.ofNat 25, Int.negSucc 28,
    Int.ofNat 30, Int.negSucc 39, Int.ofNat 108, Int.negSucc 141, Int.ofNat 63, Int.negSucc 61, Int.ofNat 34, Int.ofNat 120,
    Int.negSucc 125, Int.negSucc 50, Int.ofNat 106, Int.negSucc 1, Int.negSucc 59, Int.ofNat 20, Int.ofNat 24, Int.negSucc 22,
    Int.ofNat 0, Int.ofNat 10, Int.negSucc 8, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4, Int.negSucc 0, Int.ofNat 7, Int.ofNat 2, Int.negSucc 5, Int.negSucc 3, Int.ofNat 6, Int.ofNat 7,
    Int.negSucc 0, Int.negSucc 3, Int.ofNat 2, Int.ofNat 7, Int.ofNat 1, Int.negSucc 5, Int.negSucc 7, Int.ofNat 5,
    Int.negSucc 5, Int.ofNat 10, Int.negSucc 24, Int.ofNat 26, Int.negSucc 12, Int.ofNat 14, Int.negSucc 3, Int.negSucc 27,
    Int.ofNat 22, Int.ofNat 13, Int.negSucc 19, Int.negSucc 2, Int.ofNat 11, Int.negSucc 2, Int.negSucc 5, Int.ofNat 3,
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 2, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 2, Int.ofNat 0, Int.ofNat 5,
    Int.negSucc 3, Int.negSucc 3, Int.ofNat 3, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc3_p7 : List (List Int) := [
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc3_p8 : List (List Int) := [
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_btenc3_p9 : List (List Int) := [
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LL_btenc3_M : List (List Int) := st_LL_btenc3_p0 ++ st_LL_btenc3_p1 ++ st_LL_btenc3_p2 ++ st_LL_btenc3_p3 ++ st_LL_btenc3_p4 ++ st_LL_btenc3_p5 ++ st_LL_btenc3_p6 ++ st_LL_btenc3_p7 ++ st_LL_btenc3_p8 ++ st_LL_btenc3_p9
def st_LL_btenc3 : List (List Int) × Nat := (st_LL_btenc3_M, 8354820433)
theorem cert_LL_btenc3 :
    bTube2DEq (fStageBTenChunk true true 12 4 raw_sep_bL_cL_2a_uvs raw_sep_bL_cL_2a_uvs)
      st_LL_btenc3 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

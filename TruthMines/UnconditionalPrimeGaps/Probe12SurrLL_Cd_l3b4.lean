import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_Cd_l3b3

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_LL_l3b_c4_fst_p0 : List (List Int) := [
  [
    Int.negSucc 68823532626242, Int.ofNat 35448971522147, Int.ofNat 128159426405227, Int.negSucc 137568423818112, Int.ofNat 2425448051952, Int.ofNat 100512794981766, Int.negSucc 85069502048555, Int.ofNat 17960404936569,
    Int.ofNat 19242456535595, Int.negSucc 17517405120611, Int.ofNat 5440200879859, Int.ofNat 582311292583, Int.negSucc 1222482629381, Int.ofNat 554580150002, Int.negSucc 148728222131, Int.ofNat 26592781116,
    Int.negSucc 3254966487, Int.ofNat 204163495, Int.negSucc 27274869, Int.ofNat 44921749, Int.ofNat 86999978, Int.negSucc 78367467, Int.negSucc 62949092, Int.ofNat 88734374,
    Int.ofNat 8962760, Int.negSucc 60486747, Int.ofNat 21158508, Int.ofNat 21264369, Int.negSucc 19590828, Int.ofNat 984804, Int.ofNat 6771160, Int.negSucc 4033308,
    Int.ofNat 171698, Int.ofNat 1022350, Int.negSucc 624461, Int.ofNat 124233, Int.ofNat 42540, Int.ofNat 40489, Int.negSucc 2434, Int.negSucc 351511,
    Int.ofNat 52836, Int.ofNat 956961, Int.ofNat 1391423, Int.negSucc 11320323, Int.ofNat 39957871, Int.negSucc 108477821, Int.ofNat 52762779, Int.ofNat 845843866,
    Int.negSucc 3353837165, Int.ofNat 6121885295, Int.negSucc 4559668467, Int.negSucc 5188516443, Int.ofNat 20127871260, Int.negSucc 31489146042, Int.ofNat 33995266666, Int.negSucc 31267940221
],
  [
    Int.negSucc 16930846302343, Int.ofNat 9141661516288, Int.ofNat 30766370886266, Int.negSucc 33796858131829, Int.ofNat 1474520668941, Int.ofNat 23908117722676, Int.negSucc 20854870081920, Int.ofNat 4791250332445,
    Int.ofNat 4457222973472, Int.negSucc 4270763104686, Int.ofNat 1401993927219, Int.ofNat 89954792408, Int.negSucc 278200011438, Int.ofNat 130208734195, Int.negSucc 35399731773, Int.ofNat 6385146365,
    Int.negSucc 783958691, Int.ofNat 49083415, Int.negSucc 6352217, Int.ofNat 10801448, Int.ofNat 17984132, Int.negSucc 15451325, Int.negSucc 14342370, Int.ofNat 17042242,
    Int.ofNat 3901216, Int.negSucc 12434628, Int.ofNat 3629985, Int.ofNat 4751350, Int.negSucc 4518611, Int.ofNat 326396, Int.ofNat 1859337, Int.negSucc 1138824,
    Int.negSucc 66902, Int.ofNat 345011, Int.negSucc 136232, Int.ofNat 8727, Int.ofNat 8873, Int.negSucc 16650, Int.ofNat 48239, Int.negSucc 22377,
    Int.negSucc 179462, Int.ofNat 169355, Int.ofNat 479097, Int.negSucc 607674, Int.negSucc 1188277, Int.ofNat 11867223, Int.negSucc 71376540, Int.ofNat 233113497,
    Int.negSucc 383617563, Int.ofNat 89973885, Int.ofNat 1045901418, Int.negSucc 2669292445, Int.ofNat 3673219838, Int.negSucc 3310635351, Int.ofNat 2046876094, Int.negSucc 991936749
],
  [
    Int.ofNat 104356252329275, Int.negSucc 54106870464961, Int.negSucc 193679371534555, Int.ofNat 208534483899437, Int.negSucc 4375833113024, Int.negSucc 151755245082254, Int.ofNat 128930189929970, Int.negSucc 27513160950934,
    Int.negSucc 28983543346123, Int.ofNat 26552836348412, Int.negSucc 8311540851923, Int.negSucc 835933122957, Int.ofNat 1834352278898, Int.negSucc 835663545747, Int.ofNat 224513320730, Int.negSucc 40191716191,
    Int.ofNat 4934036663, Int.negSucc 306874299, Int.ofNat 41287552, Int.negSucc 68243403, Int.negSucc 142678900, Int.ofNat 126123347, Int.ofNat 103815826, Int.negSucc 146597711,
    Int.negSucc 14142295, Int.ofNat 99999987, Int.negSucc 34464742, Int.negSucc 35115017, Int.ofNat 30901045, Int.negSucc 1002958, Int.negSucc 10258554, Int.ofNat 5990044,
    Int.negSucc 473350, Int.negSucc 1421986, Int.ofNat 1017710, Int.negSucc 248257, Int.negSucc 57352, Int.negSucc 99145, Int.ofNat 63037, Int.ofNat 638355,
    Int.negSucc 380190, Int.negSucc 1527377, Int.negSucc 1831835, Int.ofNat 20118521, Int.negSucc 76246118, Int.ofNat 220309697, Int.negSucc 208384792, Int.negSucc 1214854512,
    Int.ofNat 5651533113, Int.negSucc 11258560823, Int.ofNat 10105338215, Int.ofNat 5534090659, Int.negSucc 31793523893, Int.ofNat 53500301245, Int.negSucc 60112505091, Int.ofNat 56661548145
],
  [
    Int.ofNat 78835235169218, Int.negSucc 44197019167176, Int.negSucc 140297354919185, Int.ofNat 157120130724342, Int.negSucc 10108237460504, Int.negSucc 108300222044323, Int.ofNat 96831961205862, Int.negSucc 23628009498442,
    Int.negSucc 19826788738859, Int.ofNat 19822207419408, Int.negSucc 6806030023013, Int.negSucc 205506061274, Int.ofNat 1207304069705, Int.negSucc 582276017755, Int.ofNat 160242578939, Int.negSucc 29131246535,
    Int.ofNat 3630794344, Int.negSucc 217872482, Int.ofNat 28984990, Int.negSucc 50450809, Int.negSucc 119157718, Int.ofNat 94518891, Int.ofNat 95738348, Int.negSucc 118147751,
    Int.negSucc 21724046, Int.ofNat 85353724, Int.negSucc 23963410, Int.negSucc 31976544, Int.ofNat 25011196, Int.ofNat 166155, Int.negSucc 8780564, Int.ofNat 4978792,
    Int.negSucc 360070, Int.negSucc 1229139, Int.ofNat 874557, Int.negSucc 236037, Int.negSucc 15432, Int.negSucc 34542, Int.negSucc 52730, Int.ofNat 427758,
    Int.negSucc 77970, Int.negSucc 1011214, Int.negSucc 1351687, Int.ofNat 11637491, Int.negSucc 41535274, Int.ofNat 113082144, Int.negSucc 57919271, Int.negSucc 865551277,
    Int.ofNat 3456936223, Int.negSucc 6340727645, Int.ofNat 4781342278, Int.ofNat 5234109682, Int.negSucc 20655774037, Int.ofNat 32431409707, Int.negSucc 35073472375, Int.ofNat 32290552977
],
  [
    Int.negSucc 54762208480192, Int.ofNat 24338902434423, Int.ofNat 108978966949145, Int.negSucc 109946894639742, Int.negSucc 5986484953326, Int.ofNat 87357582081813, Int.negSucc 68349247240266, Int.ofNat 10982818807112,
    Int.ofNat 17716847254509, Int.negSucc 14212859492889, Int.ofNat 3714553802760, Int.ofNat 959359980713, Int.negSucc 1180460097091, Int.ofNat 498337610588, Int.negSucc 129242728774, Int.ofNat 22592518013,
    Int.negSucc 2701761700, Int.ofNat 179099022, Int.negSucc 24391489, Int.ofNat 37314588, Int.ofNat 55102072, Int.negSucc 63040974, Int.negSucc 28921859, Int.ofNat 61090703,
    Int.negSucc 6121760, Int.negSucc 35938712, Int.ofNat 19269693, Int.ofNat 10264651, Int.negSucc 13662817, Int.ofNat 1932791, Int.ofNat 4244311, Int.negSucc 2704948,
    Int.ofNat 92625, Int.ofNat 649351, Int.negSucc 359138, Int.ofNat 34796, Int.ofNat 63379, Int.ofNat 73958, Int.negSucc 104220, Int.negSucc 322072,
    Int.ofNat 223031, Int.ofNat 893891, Int.ofNat 1190771, Int.negSucc 12321273, Int.ofNat 46377472, Int.negSucc 134108110, Int.ofNat 127028989, Int.ofNat 740136865,
    Int.negSucc 3443016087, Int.ofNat 6856082821, Int.negSucc 6146126467, Int.negSucc 3391406857, Int.ofNat 19398747648, Int.negSucc 32633265761, Int.ofNat 36671674934, Int.negSucc 34573129720
],
  [
    Int.negSucc 100983099152432, Int.ofNat 53330055168823, Int.ofNat 185660601802333, Int.negSucc 201684827152774, Int.ofNat 6252840605711, Int.ofNat 144967614983988, Int.negSucc 124594925215014, Int.ofNat 27478108941453,
    Int.ofNat 27415533472646, Int.negSucc 25609601659053, Int.ofNat 8191354316680, Int.ofNat 685573673498, Int.negSucc 1723006237094, Int.ofNat 794298021790, Int.negSucc 214514880029, Int.ofNat 38530067894,
    Int.negSucc 4738339593, Int.ofNat 294842333, Int.negSucc 39533061, Int.ofNat 66346380, Int.ofNat 132278999, Int.negSucc 116135157, Int.negSucc 98155163, Int.ofNat 133680388,
    Int.ofNat 16228423, Int.negSucc 92447852, Int.ofNat 30993383, Int.ofNat 33109178, Int.negSucc 29726168, Int.ofNat 1179077, Int.ofNat 10469723, Int.negSucc 6116940,
    Int.ofNat 195635, Int.ofNat 1567436, Int.negSucc 933285, Int.ofNat 195085, Int.ofNat 41980, Int.ofNat 40199, Int.ofNat 57846, Int.negSucc 465473,
    Int.negSucc 92989, Int.ofNat 1278386, Int.ofNat 2083557, Int.negSucc 13776563, Int.ofNat 45455823, Int.negSucc 114672518, Int.negSucc 10440747, Int.ofNat 1221248631,
    Int.negSucc 4296458914, Int.ofNat 7227224005, Int.negSucc 4262124082, Int.negSucc 8735575406, Int.ofNat 27157144976, Int.negSucc 40023893861, Int.ofNat 41655260036, Int.negSucc 37401935727
],
  [
    Int.negSucc 842943075361, Int.ofNat 4879631961561, Int.negSucc 6479748514493, Int.negSucc 1134438849511, Int.ofNat 9145771624656, Int.negSucc 7268940269914, Int.negSucc 281163138511, Int.ofNat 4035510311761,
    Int.negSucc 2545364622517, Int.ofNat 110549818312, Int.ofNat 768943836624, Int.negSucc 562167510400, Int.ofNat 223704712291, Int.negSucc 58803020192, Int.ofNat 10708755366, Int.negSucc 1323794560,
    Int.ofNat 93186943, Int.negSucc 14454084, Int.ofNat 2187831, Int.ofNat 107250, Int.ofNat 11387039, Int.ofNat 2026585, Int.negSucc 19056893, Int.ofNat 5762464,
    Int.ofNat 13481907, Int.negSucc 9780935, Int.negSucc 2865188, Int.ofNat 6004314, Int.negSucc 2360247, Int.negSucc 882893, Int.ofNat 1693688, Int.negSucc 774322,
    Int.negSucc 183806, Int.ofNat 304469, Int.negSucc 84357, Int.ofNat 28867, Int.negSucc 47142, Int.negSucc 80086, Int.ofNat 200309, Int.ofNat 165850,
    Int.negSucc 567208, Int.negSucc 320175, Int.ofNat 192512, Int.ofNat 8293527, Int.negSucc 39308923, Int.ofNat 133863186, Int.negSucc 270861910, Int.negSucc 25467594,
    Int.ofNat 1796430349, Int.negSucc 5190203743, Int.ofNat 7347885065, Int.negSucc 3711054280, Int.negSucc 6512828921, Int.ofNat 17829012974, Int.negSucc 24057859094, Int.ofNat 24942224032
],
  [
    Int.ofNat 95579379771911, Int.negSucc 50063631244934, Int.negSucc 176471918016777, Int.ofNat 190936167003197, Int.negSucc 5054401327349, Int.negSucc 138016891334009, Int.ofNat 118000388619827, Int.negSucc 25639742112383,
    Int.negSucc 26223331220634, Int.ofNat 24279666875467, Int.negSucc 7691705771931, Int.negSucc 700826973478, Int.ofNat 1652842958409, Int.negSucc 757887483970, Int.ofNat 204199165320, Int.negSucc 36624227002,
    Int.ofNat 4501885819, Int.negSucc 278137071, Int.ofNat 36965899, Int.negSucc 61205817, Int.negSucc 130589995, Int.ofNat 112295757, Int.ofNat 97917050, Int.negSucc 132735390,
    Int.negSucc 16367966, Int.ofNat 92053986, Int.negSucc 29832469, Int.negSucc 32904817, Int.ofNat 27978645, Int.negSucc 721309, Int.negSucc 9416911, Int.ofNat 5562232,
    Int.negSucc 467954, Int.negSucc 1344040, Int.ofNat 968821, Int.negSucc 233176, Int.negSucc 60701, Int.negSucc 81259, Int.ofNat 57085, Int.ofNat 592591,
    Int.negSucc 368808, Int.negSucc 1447335, Int.negSucc 1652887, Int.ofNat 19069998, Int.negSucc 72813825, Int.ofNat 211936264, Int.negSucc 211610759, Int.negSucc 1114556961,
    Int.ofNat 5314606319, Int.negSucc 10712189760, Int.ofNat 9823274162, Int.ofNat 4780125963, Int.negSucc 29619931111, Int.ofNat 50379034187, Int.negSucc 56925431303, Int.ofNat 53841040793
]
]

private def cd_LL_l3b_c4_fst_p1 : List (List Int) := [
  [
    Int.ofNat 56598282499501, Int.negSucc 36922003388230, Int.negSucc 91323845925639, Int.ofNat 112159112481923, Int.negSucc 17901981212725, Int.negSucc 67828356362614, Int.ofNat 68632288694968, Int.negSucc 21418737843767,
    Int.negSucc 10988393606269, Int.ofNat 13852946003563, Int.negSucc 5707216823522, Int.ofNat 517550055483, Int.ofNat 587976611035, Int.negSucc 341423944327, Int.ofNat 100408037414, Int.negSucc 18990889614,
    Int.ofNat 2451110023, Int.negSucc 133938655, Int.ofNat 16737466, Int.negSucc 33142087, Int.negSucc 99263365, Int.ofNat 61582874, Int.ofNat 94674565, Int.negSucc 91017715,
    Int.negSucc 34972695, Int.ofNat 73938139, Int.negSucc 11798277, Int.negSucc 30902435, Int.ofNat 19686819, Int.ofNat 1547964, Int.negSucc 7781554, Int.ofNat 4326580,
    Int.negSucc 258283, Int.negSucc 1174800, Int.ofNat 804685, Int.negSucc 232226, Int.ofNat 17310, Int.ofNat 50750, Int.negSucc 192024, Int.ofNat 218038,
    Int.ofNat 276100, Int.negSucc 565446, Int.negSucc 953098, Int.ofNat 3480951, Int.negSucc 7444657, Int.ofNat 6396652, Int.ofNat 100766046, Int.negSucc 563867357,
    Int.ofNat 1382008951, Int.negSucc 1563550360, Int.negSucc 579854121, Int.ofNat 5383940918, Int.negSucc 10412300411, Int.ofNat 12456715863, Int.negSucc 11032389601, Int.ofNat 8735231555
],
  [
    Int.negSucc 53357883063569, Int.ofNat 21998308202037, Int.ofNat 109290392754500, Int.negSucc 107330332382988, Int.negSucc 9371799653330, Int.ofNat 88415483212639, Int.negSucc 66889329597355, Int.ofNat 9212382254590,
    Int.ofNat 18352912415727, Int.negSucc 13983438473820, Int.ofNat 3351466928198, Int.ofNat 1153884959589, Int.negSucc 1242280855971, Int.ofNat 510898821102, Int.negSucc 130769319884, Int.ofNat 22648460099,
    Int.negSucc 2689757396, Int.ofNat 182480352, Int.negSucc 25775055, Int.ofNat 38796047, Int.ofNat 54506262, Int.negSucc 69641442, Int.negSucc 21556222, Int.ofNat 64392782,
    Int.negSucc 14629979, Int.negSucc 34473370, Int.ofNat 23111889, Int.ofNat 8244728, Int.negSucc 13765029, Int.ofNat 2291383, Int.ofNat 3768597, Int.negSucc 2320748,
    Int.ofNat 121104, Int.ofNat 466335, Int.negSucc 287010, Int.ofNat 33333, Int.ofNat 55021, Int.ofNat 115110, Int.negSucc 158561, Int.negSucc 361179,
    Int.ofNat 372631, Int.ofNat 871508, Int.ofNat 1097872, Int.negSucc 13324810, Int.ofNat 51957268, Int.negSucc 154281190, Int.ofNat 174718495, Int.ofNat 707759640,
    Int.negSucc 3625722736, Int.ofNat 7540223823, Int.negSucc 7295164226, Int.negSucc 2481657969, Int.ofNat 19706733159, Int.negSucc 34507392831, Int.ofNat 39557857104, Int.negSucc 37724859582
],
  [
    Int.negSucc 81290195471068, Int.ofNat 45528529255370, Int.ofNat 144746952373332, Int.negSucc 162017904246160, Int.ofNat 10332283716356, Int.ofNat 111755457159799, Int.negSucc 99852920393424, Int.ofNat 24325814063426,
    Int.ofNat 20470265555144, Int.negSucc 20441094907099, Int.ofNat 7010111935483, Int.ofNat 217887407108, Int.negSucc 1247354344052, Int.ofNat 601074834321, Int.negSucc 165360601446, Int.ofNat 30051939011,
    Int.negSucc 3745377523, Int.ofNat 227580225, Int.negSucc 31071183, Int.ofNat 54658822, Int.ofNat 121063369, Int.negSucc 100363779, Int.negSucc 93826831, Int.ofNat 121033297,
    Int.ofNat 18400530, Int.negSucc 85765264, Int.ofNat 26549396, Int.ofNat 31644236, Int.negSucc 26536007, Int.ofNat 231577, Int.ofNat 9452309, Int.negSucc 5223461,
    Int.ofNat 150393, Int.ofNat 1314293, Int.negSucc 811405, Int.ofNat 211465, Int.negSucc 11644, Int.ofNat 17389, Int.ofNat 134316, Int.negSucc 330175,
    Int.negSucc 253934, Int.ofNat 812724, Int.ofNat 1620224, Int.negSucc 6975415, Int.ofNat 18468501, Int.negSucc 32605040, Int.negSucc 117030173, Int.ofNat 908950732,
    Int.negSucc 2508381389, Int.ofNat 3344672641, Int.negSucc 244629330, Int.negSucc 8065277405, Int.ofNat 17794767683, Int.negSucc 22893952096, Int.ofNat 21583631693, Int.negSucc 18009259763
],
  [
    Int.ofNat 4241518372990, Int.ofNat 4407860172481, Int.negSucc 19837790793939, Int.ofNat 9307565107074, Int.ofNat 13341947313438, Int.negSucc 18774842272531, Int.ofNat 6370470700804, Int.ofNat 4529311017501,
    Int.negSucc 5285273351087, Int.ofNat 1546988795318, Int.ofNat 711567786068, Int.negSucc 881312269398, Int.ofNat 429424884828, Int.negSucc 131440899004, Int.ofNat 27745822554, Int.negSucc 4084737179,
    Int.ofNat 389794651, Int.negSucc 37997798, Int.ofNat 4927006, Int.negSucc 2423191, Int.ofNat 18071154, Int.ofNat 1738639, Int.negSucc 27733853, Int.ofNat 11424138,
    Int.ofNat 17564674, Int.negSucc 15581930, Int.negSucc 3047490, Int.ofNat 8900964, Int.negSucc 3083582, Int.negSucc 1625224, Int.ofNat 1986473, Int.negSucc 697606,
    Int.negSucc 159792, Int.ofNat 253754, Int.negSucc 102590, Int.ofNat 72987, Int.negSucc 85360, Int.negSucc 89580, Int.ofNat 258100, Int.ofNat 206753,
    Int.negSucc 654328, Int.negSucc 537314, Int.negSucc 6269, Int.ofNat 11697607, Int.negSucc 53089894, Int.ofNat 176766993, Int.negSucc 333245743, Int.negSucc 156650047,
    Int.ofNat 2658851823, Int.negSucc 7149049699, Int.ofNat 9506011756, Int.negSucc 3677536327, Int.negSucc 10843205003, Int.ofNat 26149740295, Int.negSucc 34027908708, Int.ofNat 34696800684
],
  [
    Int.ofNat 78385155031242, Int.negSucc 42105305306505, Int.negSucc 142829841938218, Int.ofNat 156466922117479, Int.negSucc 6312241564306, Int.negSucc 111168633416891, Int.ofNat 96593616390391, Int.negSucc 21941518264735,
    Int.negSucc 20834059978485, Int.ofNat 19825728100528, Int.negSucc 6470151082163, Int.negSucc 441285660815, Int.ofNat 1299321278783, Int.negSucc 606074822599, Int.ofNat 164509157430, Int.negSucc 29647438094,
    Int.ofNat 3655134287, Int.negSucc 223622714, Int.ofNat 29107959, Int.negSucc 48777469, Int.negSucc 104458306, Int.ofNat 85620965, Int.ofNat 82718242, Int.negSucc 103419359,
    Int.negSucc 18667213, Int.ofNat 74162727, Int.negSucc 21341611, Int.negSucc 27503969, Int.ofNat 22485801, Int.negSucc 445430, Int.negSucc 7992062, Int.ofNat 4796000,
    Int.negSucc 308501, Int.negSucc 1237423, Int.ofNat 815869, Int.negSucc 178279, Int.negSucc 53466, Int.negSucc 30379, Int.negSucc 6989, Int.ofNat 427752,
    Int.negSucc 121979, Int.negSucc 1155847, Int.negSucc 1463640, Int.ofNat 13872802, Int.negSucc 50662411, Int.ofNat 142082191, Int.negSucc 103956240, Int.negSucc 936395671,
    Int.ofNat 4001374941, Int.negSucc 7630309681, Int.ofNat 6278868210, Int.ofNat 5078163068, Int.negSucc 23278408437, Int.ofNat 37727996646, Int.negSucc 41560812656, Int.ofNat 38716547029
],
  [
    Int.ofNat 48647820921138, Int.negSucc 33710524121835, Int.negSucc 74921078780206, Int.ofNat 96169559806644, Int.negSucc 19458601507664, Int.negSucc 54504962907830, Int.ofNat 58653339388823, Int.negSucc 20122359944832,
    Int.negSucc 8190214379010, Int.ofNat 11751355619987, Int.negSucc 5213506871275, Int.ofNat 696906472527, Int.ofNat 399437118990, Int.negSucc 264308993056, Int.ofNat 80734413238, Int.negSucc 15590553433,
    Int.ofNat 2041341606, Int.negSucc 107410449, Int.ofNat 12716488, Int.negSucc 27134567, Int.negSucc 83825616, Int.ofNat 45345328, Int.ofNat 86673512, Int.negSucc 72668072,
    Int.negSucc 37885523, Int.ofNat 63282859, Int.negSucc 6246644, Int.negSucc 27977108, Int.ofNat 16861889, Int.ofNat 1599671, Int.negSucc 7333249, Int.ofNat 4127323,
    Int.negSucc 72772, Int.negSucc 1222772, Int.ofNat 717260, Int.negSucc 185078, Int.ofNat 22676, Int.ofNat 101926, Int.negSucc 272822, Int.ofNat 75559,
    Int.ofNat 589731, Int.negSucc 361064, Int.negSucc 1005233, Int.negSucc 1196192, Int.ofNat 14280325, Int.negSucc 66044164, Int.ofNat 238153911, Int.negSucc 506429920,
    Int.ofNat 312546373, Int.ofNat 1338524872, Int.negSucc 4473794446, Int.ofNat 6960772697, Int.negSucc 6128461679, Int.ofNat 1964476442, Int.ofNat 2669201601, Int.negSucc 5250621386
],
  [
    Int.negSucc 54200382658442, Int.ofNat 22710921980645, Int.ofNat 110352835071342, Int.negSucc 108968534498641, Int.negSucc 8795742218202, Int.ofNat 89136761083236, Int.negSucc 67884419609023, Int.ofNat 9651443128066,
    Int.ofNat 18437209617042, Int.negSucc 14191385127034, Int.ofNat 3467199453991, Int.ofNat 1124174713334, Int.negSucc 1242145437878, Int.ofNat 513585917084, Int.negSucc 131805866219, Int.ofNat 22872353429,
    Int.negSucc 2728410488, Int.ofNat 182368202, Int.negSucc 25840889, Int.ofNat 38961105, Int.ofNat 64262584, Int.negSucc 75747448, Int.negSucc 29711717, Int.ofNat 74995344,
    Int.negSucc 13373368, Int.negSucc 42060816, Int.ofNat 24890264, Int.ofNat 10976077, Int.negSucc 14794621, Int.ofNat 1849016, Int.ofNat 3769084, Int.negSucc 2254783,
    Int.ofNat 329937, Int.ofNat 370026, Int.negSucc 366326, Int.ofNat 87292, Int.ofNat 55128, Int.ofNat 148461, Int.negSucc 219802, Int.negSucc 468160,
    Int.ofNat 669237, Int.ofNat 985511, Int.ofNat 856622, Int.negSucc 16700266, Int.ofNat 69179504, Int.negSucc 214730967, Int.ofNat 308240609, Int.ofNat 662467306,
    Int.negSucc 4304710396, Int.ofNat 9749158714, Int.negSucc 10708996951, Int.negSucc 232491007, Int.ofNat 21600271619, Int.negSucc 41340972367, Int.ofNat 49363263753, Int.negSucc 48160627467
],
  [
    Int.negSucc 60054412396313, Int.ofNat 39943068050753, Int.ofNat 95509470549404, Int.negSucc 118896280930219, Int.ofNat 20532689265921, Int.ofNat 70534608375244, Int.negSucc 72691387634924, Int.ofNat 23356699838632,
    Int.ofNat 11210172252195, Int.negSucc 14660412398751, Int.ofNat 6183066388617, Int.negSucc 648629305059, Int.negSucc 582596131785, Int.ofNat 350984710556, Int.negSucc 104383170684, Int.ofNat 19864658123,
    Int.negSucc 2588240975, Int.ofNat 140557721, Int.negSucc 18668815, Int.ofNat 37992228, Int.ofNat 116340563, Int.negSucc 76133931, Int.negSucc 106380351, Int.ofNat 109531076,
    Int.ofNat 34845111, Int.negSucc 86150720, Int.ofNat 16761982, Int.ofNat 35136242, Int.negSucc 23182774, Int.negSucc 1852945, Int.ofNat 8810734, Int.negSucc 4612699,
    Int.ofNat 263968, Int.ofNat 1180634, Int.negSucc 846036, Int.ofNat 282258, Int.negSucc 59250, Int.negSucc 38502, Int.ofNat 239570, Int.negSucc 217301,
    Int.negSucc 359918, Int.ofNat 415521, Int.ofNat 954264, Int.negSucc 975028, Int.negSucc 3697860, Int.ofNat 30981586, Int.negSucc 173100107, Int.ofNat 537019317,
    Int.negSucc 828245674, Int.ofNat 49285227, Int.ofNat 2623394907, Int.negSucc 6231921222, Int.ofNat 8199537653, Int.negSucc 6968105881, Int.ofNat 3809390031, Int.negSucc 1320818081
]
]

private def cd_LL_l3b_c4_fst_p2 : List (List Int) := [
  [
    Int.negSucc 29475241292006, Int.ofNat 20785847564428, Int.ofNat 44739067182724, Int.negSucc 58215589346004, Int.ofNat 12512460580467, Int.ofNat 32350404220421, Int.negSucc 35476711215537, Int.ofNat 12487794562951,
    Int.ofNat 4752691336032, Int.negSucc 7103351425371, Int.ofNat 3219418472333, Int.negSucc 469282261338, Int.negSucc 222537289473, Int.ofNat 154822972007, Int.negSucc 47899683456, Int.ofNat 9313477718,
    Int.negSucc 1231019515, Int.ofNat 62600284, Int.negSucc 7414887, Int.ofNat 16136220, Int.ofNat 57261334, Int.negSucc 30938964, Int.negSucc 58393134, Int.ofNat 50859738,
    Int.ofNat 24283631, Int.negSucc 43481074, Int.ofNat 4716871, Int.ofNat 18901850, Int.negSucc 10842195, Int.negSucc 1323088, Int.ofNat 4442817, Int.negSucc 2446509,
    Int.ofNat 183213, Int.ofNat 675371, Int.negSucc 488179, Int.ofNat 150034, Int.negSucc 15610, Int.negSucc 41671, Int.ofNat 129426, Int.negSucc 111983,
    Int.negSucc 169275, Int.ofNat 279511, Int.ofNat 433482, Int.negSucc 1258665, Int.ofNat 1731013, Int.ofNat 3141230, Int.negSucc 60299642, Int.ofNat 266496390,
    Int.negSucc 574183431, Int.ofNat 506743717, Int.ofNat 606585698, Int.negSucc 2718230036, Int.ofNat 4637134906, Int.negSucc 5092358270, Int.ofNat 4135607106, Int.negSucc 3008709335
],
  [
    Int.ofNat 117327230527817, Int.negSucc 53166153345154, Int.negSucc 231636409975851, Int.ofNat 235422366385261, Int.ofNat 10757523675577, Int.negSucc 185233946917723, Int.ofNat 146263951093060, Int.negSucc 24387164427945,
    Int.negSucc 37341852563866, Int.ofNat 30389529783703, Int.negSucc 8124482234856, Int.negSucc 1923635745182, Int.ofNat 2474200048168, Int.negSucc 1052634077588, Int.ofNat 274025783121, Int.negSucc 48027149590,
    Int.ofNat 5764812474, Int.negSucc 378385212, Int.ofNat 51593835, Int.negSucc 79546587, Int.negSucc 128121658, Int.ofNat 139551285, Int.ofNat 72073077, Int.negSucc 140805002,
    Int.ofNat 9816359, Int.ofNat 85068233, Int.negSucc 42246388, Int.negSucc 25316013, Int.ofNat 30403171, Int.negSucc 3559747, Int.negSucc 9294111, Int.ofNat 5808952,
    Int.negSucc 361698, Int.negSucc 1336997, Int.ofNat 849736, Int.negSucc 129004, Int.negSucc 126837, Int.negSucc 176038, Int.ofNat 246749, Int.ofNat 757906,
    Int.negSucc 660097, Int.negSucc 1953182, Int.negSucc 2336773, Int.ofNat 27991375, Int.negSucc 108269772, Int.ofNat 319749287, Int.negSucc 350719932, Int.negSucc 1526495194,
    Int.ofNat 7659696245, Int.negSucc 15791303043, Int.ofNat 15057715586, Int.ofNat 5708929719, Int.negSucc 41937559784, Int.ofNat 72840649403, Int.negSucc 83187363048, Int.ofNat 79172408963
],
  [
    Int.negSucc 36599747143045, Int.negSucc 2460097908442, Int.ofNat 106749604769388, Int.negSucc 75834960177267, Int.negSucc 42330284797824, Int.ofNat 94124996610871, Int.negSucc 48883700015776, Int.negSucc 8674461439073,
    Int.ofNat 23490455380694, Int.negSucc 10829559432096, Int.negSucc 490078736533, Int.ofNat 3042484217408, Int.negSucc 1794740093879, Int.ofNat 609346712663, Int.negSucc 139156704137, Int.ofNat 22046739756,
    Int.negSucc 2344847737, Int.ofNat 192267516, Int.negSucc 25807171, Int.ofNat 24579594, Int.negSucc 28301278, Int.negSucc 35375763, Int.ofNat 70266505, Int.negSucc 5188040,
    Int.negSucc 56517986, Int.ofNat 29932990, Int.ofNat 18719162, Int.negSucc 21990558, Int.ofNat 2697374, Int.ofNat 5747897, Int.negSucc 3923510, Int.ofNat 891691,
    Int.ofNat 477386, Int.negSucc 482334, Int.ofNat 169010, Int.negSucc 202379, Int.ofNat 270477, Int.ofNat 300610, Int.negSucc 797763, Int.negSucc 737481,
    Int.ofNat 1985294, Int.ofNat 1922592, Int.ofNat 567924, Int.negSucc 38996976, Int.ofNat 172691383, Int.negSucc 565775425, Int.ofNat 1009409762, Int.ofNat 783324128,
    Int.negSucc 9155696020, Int.ofNat 23527155542, Int.negSucc 29934900918, Int.ofNat 8960548580, Int.ofNat 39771846948, Int.negSucc 89486547736, Int.ofNat 113810928872, Int.negSucc 114763272785
],
  [
    Int.ofNat 71764639472711, Int.negSucc 20581971903310, Int.negSucc 163304784961241, Int.ofNat 145510167170594, Int.ofNat 30989922978972, Int.negSucc 136062263796808, Int.ofNat 91505467850161, Int.negSucc 4726949809997,
    Int.negSucc 30245255850289, Int.ofNat 19423468740071, Int.negSucc 3069787242988, Int.negSucc 2708405465395, Int.ofNat 2154654780198, Int.negSucc 819970394813, Int.ofNat 201254170349, Int.negSucc 33804469122,
    Int.ofNat 3862836846, Int.negSucc 278227224, Int.ofNat 37313553, Int.negSucc 47839636, Int.negSucc 29672390, Int.ofNat 74875294, Int.negSucc 17396480, Int.negSucc 48134679,
    Int.ofNat 38354243, Int.ofNat 12329494, Int.negSucc 27264362, Int.ofNat 4498449, Int.ofNat 10148934, Int.negSucc 5263744, Int.negSucc 1405980, Int.ofNat 1953419,
    Int.negSucc 353783, Int.negSucc 338963, Int.ofNat 226075, Int.ofNat 102778, Int.negSucc 230442, Int.negSucc 237879, Int.ofNat 572759, Int.ofNat 726754,
    Int.negSucc 1374084, Int.negSucc 2003034, Int.negSucc 1463631, Int.ofNat 34899216, Int.negSucc 146725238, Int.ofNat 463965712, Int.negSucc 722472857, Int.negSucc 1163661604,
    Int.ofNat 8707027816, Int.negSucc 20502607384, Int.ofNat 23663783342, Int.negSucc 2165273351, Int.negSucc 42002689270, Int.ofNat 84155846021, Int.negSucc 102497429133, Int.ofNat 101101939614
],
  [
    Int.negSucc 221255151198962, Int.ofNat 94757801255290, Int.ofNat 446792465060707, Int.negSucc 444689695826099, Int.negSucc 31472065879039, Int.ofNat 359751160427207, Int.negSucc 276770249233749, Int.ofNat 41346920238703,
    Int.ofNat 73775503161506, Int.negSucc 57661473120992, Int.ofNat 14434458541591, Int.ofNat 4335834289697, Int.negSucc 4961606184383, Int.ofNat 2066178634904, Int.negSucc 532252564932, Int.ofNat 92619380424,
    Int.negSucc 11005348569, Int.ofNat 727150559, Int.negSucc 95054283, Int.ofNat 138812761, Int.ofNat 203946565, Int.negSucc 230262780, Int.negSucc 111010336, Int.ofNat 225157034,
    Int.negSucc 16923945, Int.negSucc 133957824, Int.ofNat 67319617, Int.ofNat 38239408, Int.negSucc 48123591, Int.ofNat 7497064, Int.ofNat 14212034, Int.negSucc 10238358,
    Int.ofNat 1123892, Int.ofNat 2437962, Int.negSucc 1679868, Int.ofNat 157617, Int.ofNat 428383, Int.ofNat 369839, Int.negSucc 818552, Int.negSucc 1734675,
    Int.ofNat 2278409, Int.ofNat 4754956, Int.ofNat 4161959, Int.negSucc 73247696, Int.ofNat 297944041, Int.negSucc 918304315, Int.ofNat 1276366866, Int.ofNat 3064137403,
    Int.negSucc 18989338071, Int.ofNat 42368915081, Int.negSucc 45593994707, Int.negSucc 3221472961, Int.ofNat 96796266418, Int.negSucc 182285256320, Int.ofNat 216280798814, Int.negSucc 210366884951
],
  [
    Int.ofNat 166936254700954, Int.negSucc 42934422735265, Int.negSucc 388821808568405, Int.ofNat 339082343310627, Int.ofNat 82247237964578, Int.negSucc 325977730476039, Int.ofNat 213705335137988, Int.negSucc 6734559783505,
    Int.negSucc 73470291854193, Int.ofNat 45557716042168, Int.negSucc 6365290036397, Int.negSucc 6931909559773, Int.ofNat 5277282835959, Int.negSucc 1980321335283, Int.ofNat 482081669214, Int.negSucc 80472602661,
    Int.ofNat 9140012559, Int.negSucc 662571211, Int.ofNat 88638241, Int.negSucc 109486930, Int.negSucc 66265573, Int.ofNat 180299660, Int.negSucc 51516083, Int.negSucc 115871719,
    Int.ofNat 100925663, Int.ofNat 26051209, Int.negSucc 67139775, Int.ofNat 13949861, Int.ofNat 21288724, Int.negSucc 12577402, Int.negSucc 1001488, Int.ofNat 3516925,
    Int.negSucc 1397654, Int.negSucc 309050, Int.ofNat 569189, Int.ofNat 198950, Int.negSucc 612272, Int.negSucc 692223, Int.ofNat 1684377, Int.ofNat 2068498,
    Int.negSucc 4387778, Int.negSucc 5315950, Int.negSucc 2790342, Int.ofNat 97844742, Int.negSucc 421784176, Int.ofNat 1355677178, Int.negSucc 2254817293, Int.negSucc 2685260157,
    Int.ofNat 23793938583, Int.negSucc 58243645650, Int.ofNat 70358657952, Int.negSucc 13458286657, Int.negSucc 109795537314, Int.ofNat 231023929177, Int.negSucc 286784804922, Int.ofNat 285679685720
],
  [
    Int.negSucc 81336952746444, Int.ofNat 3369865223913, Int.ofNat 221239403120789, Int.negSucc 167472556979639, Int.negSucc 75879699342284, Int.ofNat 192220621126449, Int.negSucc 107127472478061, Int.negSucc 11634681571358,
    Int.ofNat 46613642499648, Int.negSucc 23385356438295, Int.ofNat 294648516903, Int.ofNat 5632247848555, Int.negSucc 3514284120609, Int.ofNat 1223726615795, Int.negSucc 284333521490, Int.ofNat 45722730101,
    Int.negSucc 4924452649, Int.ofNat 387767691, Int.negSucc 48270271, Int.ofNat 44816539, Int.negSucc 60021334, Int.negSucc 45793560, Int.ofNat 120617891, Int.negSucc 27036171,
    Int.negSucc 85266177, Int.ofNat 59183769, Int.ofNat 23383084, Int.negSucc 38953984, Int.ofNat 6661702, Int.ofNat 10692405, Int.negSucc 6542186, Int.ofNat 426931,
    Int.ofNat 882942, Int.negSucc 299836, Int.ofNat 83144, Int.negSucc 427203, Int.ofNat 605106, Int.ofNat 466595, Int.negSucc 1464869, Int.negSucc 1388735,
    Int.ofNat 3581087, Int.ofNat 4130106, Int.ofNat 1551147, Int.negSucc 78023000, Int.ofNat 341082721, Int.negSucc 1110217885, Int.ofNat 1936000722, Int.ofNat 1768514581,
    Int.negSucc 18519001895, Int.ofNat 46764557061, Int.negSucc 58432424467, Int.ofNat 15319949122, Int.ofNat 82310818422, Int.negSucc 180669872333, Int.ofNat 227856544405, Int.negSucc 228841752691
],
  [
    Int.ofNat 146207366301915, Int.negSucc 59226926128012, Int.negSucc 301391339818091, Int.ofNat 294315974029232, Int.ofNat 27671693005436, Int.negSucc 244147431771373, Int.ofNat 183480599617345, Int.negSucc 24476752372911,
    Int.negSucc 50807208151203, Int.ofNat 38314963443905, Int.negSucc 8990624148476, Int.negSucc 3301614241245, Int.ofNat 3460837382057, Int.negSucc 1415301354215, Int.ofNat 361256968733, Int.negSucc 62474758636,
    Int.ofNat 7348896896, Int.negSucc 481591611, Int.ofNat 57940626, Int.negSucc 76979463, Int.negSucc 110528455, Int.ofNat 118848723, Int.ofNat 67678603, Int.negSucc 119006104,
    Int.negSucc 1492492, Int.ofNat 73962934, Int.negSucc 29951066, Int.negSucc 21687914, Int.ofNat 23242442, Int.negSucc 4532064, Int.negSucc 6212358, Int.ofNat 6150775,
    Int.negSucc 1532115, Int.negSucc 1505234, Int.ofNat 1382282, Int.negSucc 109462, Int.negSucc 484224, Int.negSucc 296883, Int.ofNat 953985, Int.ofNat 1593646,
    Int.negSucc 2933382, Int.negSucc 4426727, Int.negSucc 2105214, Int.ofNat 73845101, Int.negSucc 316094403, Int.ofNat 1011871008, Int.negSucc 1659459973, Int.negSucc 2131158729,
    Int.ofNat 18078657782, Int.negSucc 43854439072, Int.ofNat 52437801876, Int.negSucc 8886267181, Int.negSucc 84289042103, Int.ofNat 175339715544, Int.negSucc 216776794120, Int.ofNat 215532491148
]
]

private def cd_LL_l3b_c4_fst_p3 : List (List Int) := [
  [
    Int.negSucc 43611967044577, Int.ofNat 2123809174292, Int.ofNat 118050046321754, Int.negSucc 89740964596651, Int.negSucc 40076346192424, Int.ofNat 102501381565307, Int.negSucc 57391484227947, Int.negSucc 5997923572097,
    Int.ofNat 24833917024607, Int.negSucc 12539625537717, Int.ofNat 217074396513, Int.ofNat 2977233235215, Int.negSucc 1867019974843, Int.ofNat 651480054577, Int.negSucc 151562812860, Int.ofNat 24405558756,
    Int.negSucc 2641743418, Int.ofNat 200380219, Int.negSucc 23876537, Int.ofNat 19683320, Int.negSucc 16583637, Int.negSucc 28479055, Int.ofNat 46997839, Int.ofNat 1157564,
    Int.negSucc 38762731, Int.ofNat 18302418, Int.ofNat 12380605, Int.negSucc 15399052, Int.ofNat 3502621, Int.ofNat 4490682, Int.negSucc 4269034, Int.ofNat 564282,
    Int.ofNat 1116123, Int.negSucc 407636, Int.negSucc 192327, Int.negSucc 103479, Int.ofNat 365113, Int.ofNat 330239, Int.negSucc 1002343, Int.negSucc 1068655,
    Int.ofNat 2878181, Int.ofNat 2714643, Int.ofNat 101816, Int.negSucc 54357481, Int.ofNat 245160746, Int.negSucc 812143269, Int.ofNat 1506951187, Int.ofNat 840183532,
    Int.negSucc 12498966733, Int.ofNat 33148475757, Int.negSucc 43514869632, Int.ofNat 15748667229, Int.ofNat 51959575797, Int.negSucc 122644937940, Int.ofNat 158509387905, Int.negSucc 161104994020
],
  [
    Int.negSucc 174992222230904, Int.ofNat 91743613894603, Int.ofNat 322934840894356, Int.negSucc 349534578161089, Int.ofNat 9372256313420, Int.ofNat 252566833397903, Int.negSucc 216016661655679, Int.ofNat 46968692977274,
    Int.ofNat 48002283736213, Int.negSucc 44469550595370, Int.ofNat 14103058124637, Int.ofNat 1271138686491, Int.negSucc 3021587076395, Int.ofNat 1386403142061, Int.negSucc 373637286330, Int.ofNat 67005736079,
    Int.negSucc 8258733982, Int.ofNat 523868991, Int.negSucc 75270781, Int.ofNat 129148839, Int.ofNat 247618897, Int.negSucc 238386160, Int.negSucc 162925518, Int.ofNat 260884051,
    Int.ofNat 4581095, Int.negSucc 169561696, Int.ofNat 71166995, Int.ofNat 56911367, Int.negSucc 58136165, Int.ofNat 3006559, Int.ofNat 19648708, Int.negSucc 10460819,
    Int.negSucc 126922, Int.ofNat 2491329, Int.negSucc 1328874, Int.ofNat 337043, Int.negSucc 74926, Int.ofNat 111190, Int.ofNat 276247, Int.negSucc 593495,
    Int.negSucc 836278, Int.ofNat 1354927, Int.ofNat 3920680, Int.negSucc 9188773, Int.ofNat 11091040, Int.ofNat 30023477, Int.negSucc 472116547, Int.ofNat 2017353175,
    Int.negSucc 4221425150, Int.ofNat 3445258299, Int.ofNat 5194865612, Int.negSucc 20996472284, Int.ofNat 34833543890, Int.negSucc 37408170970, Int.ofNat 29549381364, Int.negSucc 20791373046
],
  [
    Int.ofNat 158908728040915, Int.negSucc 45126927017280, Int.negSucc 362416002726321, Int.ofNat 322256423548397, Int.ofNat 69539807887089, Int.negSucc 302135332079502, Int.ofNat 202692670273417, Int.negSucc 10081172521137,
    Int.negSucc 67250491025414, Int.ofNat 43039944986565, Int.negSucc 6725444650697, Int.negSucc 6055027772863, Int.ofNat 4795204854806, Int.negSucc 1822285917488, Int.ofNat 446904504473, Int.negSucc 75012278837,
    Int.ofNat 8568228760, Int.negSucc 624252136, Int.ofNat 85666164, Int.negSucc 112300955, Int.negSucc 61561149, Int.ofNat 173717122, Int.negSucc 50970790, Int.negSucc 105468915,
    Int.ofNat 95588814, Int.ofNat 21966264, Int.negSucc 65277742, Int.ofNat 13347170, Int.ofNat 24198627, Int.negSucc 12648610, Int.negSucc 3930994, Int.ofNat 4466743,
    Int.negSucc 290594, Int.negSucc 825700, Int.ofNat 284457, Int.ofNat 300525, Int.negSucc 447550, Int.negSucc 493557, Int.ofNat 1099408, Int.ofNat 1368167,
    Int.negSucc 2318764, Int.negSucc 3919689, Int.negSucc 3741545, Int.ofNat 66237770, Int.negSucc 271410017, Int.ofNat 842944677, Int.negSucc 1211692086, Int.negSucc 2612505431,
    Int.ofNat 16959447207, Int.negSucc 38383987452, Int.ofNat 42107670280, Int.ofNat 1063082380, Int.negSucc 85304409731, Int.ofNat 163171674166, Int.negSucc 194920582647, Int.ofNat 190280437970
],
  [
    Int.negSucc 54485203618092, Int.negSucc 5748929163018, Int.ofNat 162706932369038, Int.negSucc 113220671840616, Int.negSucc 67156111616491, Int.ofNat 143990238821132, Int.negSucc 73132218972971, Int.negSucc 14591369484450,
    Int.ofNat 36152122282426, Int.negSucc 16202863426853, Int.negSucc 1084606172361, Int.ofNat 4801851872076, Int.negSucc 2784360802339, Int.ofNat 937822389666, Int.negSucc 213023807438, Int.ofNat 33601104867,
    Int.negSucc 3510865708, Int.ofNat 288396598, Int.negSucc 34033460, Int.ofNat 24761099, Int.negSucc 84403847, Int.negSucc 7821563, Int.ofNat 124054624, Int.negSucc 59279844,
    Int.negSucc 71491049, Int.ofNat 73591597, Int.ofNat 9721912, Int.negSucc 40840982, Int.ofNat 12922038, Int.ofNat 9171055, Int.negSucc 7756972, Int.ofNat 1256834,
    Int.ofNat 727936, Int.negSucc 386510, Int.ofNat 194337, Int.negSucc 438032, Int.ofNat 560353, Int.ofNat 368035, Int.negSucc 1293979, Int.negSucc 1125343,
    Int.ofNat 3125667, Int.ofNat 3555801, Int.ofNat 1098362, Int.negSucc 67601052, Int.ofNat 297179872, Int.negSucc 971962146, Int.ofNat 1724530655, Int.ofNat 1405710058,
    Int.negSucc 15893123269, Int.ofNat 40633728504, Int.negSucc 51428915983, Int.ofNat 14840456932, Int.ofNat 69538394331, Int.negSucc 155346721239, Int.ofNat 197163786825, Int.negSucc 198654128969
],
  [
    Int.ofNat 63030934806791, Int.negSucc 24753100426000, Int.negSucc 131354196654968, Int.ofNat 127028986565216, Int.ofNat 13428907689342, Int.negSucc 106660333536554, Int.ofNat 79238314486095, Int.negSucc 9964647037671,
    Int.negSucc 22304068484381, Int.ofNat 16524912887391, Int.negSucc 3735208650039, Int.negSucc 1526814253452, Int.ofNat 1534195365764, Int.negSucc 621583318360, Int.ofNat 157923851542, Int.negSucc 27231649760,
    Int.ofNat 3160308753, Int.negSucc 202537417, Int.ofNat 19739168, Int.negSucc 20802677, Int.negSucc 20824624, Int.ofNat 13947729, Int.ofNat 24559088, Int.negSucc 15415125,
    Int.negSucc 17506552, Int.ofNat 15162295, Int.ofNat 3395933, Int.negSucc 6150437, Int.ofNat 2795507, Int.negSucc 1705814, Int.negSucc 971263, Int.ofNat 2690343,
    Int.negSucc 951321, Int.negSucc 871225, Int.ofNat 775138, Int.ofNat 4292, Int.negSucc 355043, Int.negSucc 82773, Int.ofNat 569281, Int.ofNat 834979,
    Int.negSucc 1766078, Int.negSucc 2684134, Int.negSucc 805046, Int.ofNat 44499407, Int.negSucc 193310350, Int.ofNat 626960970, Int.negSucc 1081389090, Int.negSucc 1065651554,
    Int.ofNat 10633507764, Int.negSucc 26634241728, Int.ofNat 32996703067, Int.negSucc 8073509102, Int.negSucc 47721099183, Int.ofNat 103623775639, Int.negSucc 130228615979, Int.ofNat 130593252884
],
  [
    Int.ofNat 54533553640873, Int.negSucc 25696301951336, Int.negSucc 105871872424102, Int.ofNat 109262427493448, Int.ofNat 3048481916344, Int.negSucc 84261921369926, Int.ofNat 67801466609744, Int.negSucc 12122644675544,
    Int.negSucc 16795044346047, Int.ofNat 14081862081828, Int.negSucc 3941000412784, Int.negSucc 766500430194, Int.ofNat 1097118670610, Int.negSucc 474809637640, Int.ofNat 124609932957, Int.negSucc 21936938177,
    Int.ofNat 2673567522, Int.negSucc 190550407, Int.ofNat 32850981, Int.negSucc 57975864, Int.negSucc 72320042, Int.ofNat 104883197, Int.ofNat 17092910, Int.negSucc 88653382,
    Int.ofNat 33248094, Int.ofNat 42748274, Int.negSucc 39489358, Int.negSucc 8841850, Int.ofNat 23100206, Int.negSucc 3549015, Int.negSucc 7607096, Int.ofNat 3181879,
    Int.ofNat 1077844, Int.negSucc 713927, Int.negSucc 137490, Int.ofNat 44335, Int.ofNat 180140, Int.negSucc 20381, Int.negSucc 393296, Int.negSucc 285424,
    Int.ofNat 1663726, Int.ofNat 753658, Int.negSucc 2218649, Int.negSucc 20329499, Int.ofNat 107986752, Int.negSucc 392642093, Int.ofNat 948321616, Int.negSucc 672415731,
    Int.negSucc 3586745152, Int.ofNat 13603446959, Int.negSucc 22992835038, Int.ofNat 18431585316, Int.ofNat 5743012722, Int.negSucc 37259225768, Int.ofNat 58108837625, Int.negSucc 63966851350
],
  [
    Int.negSucc 258245034092931, Int.ofNat 116586451674532, Int.ofNat 510644184424558, Int.negSucc 518282213281850, Int.negSucc 24466917715249, Int.ofNat 408447711999794, Int.negSucc 322006644254651, Int.ofNat 53387453227855,
    Int.ofNat 82368722778857, Int.negSucc 66863879591210, Int.ofNat 17792669800187, Int.ofNat 4294549196784, Int.negSucc 5469829082747, Int.ofNat 2323301895665, Int.negSucc 604370470263, Int.ofNat 105867162950,
    Int.negSucc 12671612810, Int.ofNat 839321282, Int.negSucc 113554344, Int.ofNat 175003148, Int.ofNat 248221221, Int.negSucc 283250202, Int.negSucc 133527242, Int.ofNat 271143939,
    Int.negSucc 21823234, Int.negSucc 161281589, Int.ofNat 84962449, Int.ofNat 47069132, Int.negSucc 63474827, Int.ofNat 9354046, Int.ofNat 20813555, Int.negSucc 13330880,
    Int.ofNat 33952, Int.ofNat 3417889, Int.negSucc 1637120, Int.ofNat 87567, Int.ofNat 290379, Int.ofNat 247767, Int.negSucc 303292, Int.negSucc 1277991,
    Int.ofNat 324931, Int.ofNat 3958433, Int.ofNat 6117221, Int.negSucc 49766706, Int.ofNat 176685732, Int.negSucc 485642698, Int.ofNat 279378401, Int.ofNat 3578009996,
    Int.negSucc 14538059873, Int.ofNat 26922325098, Int.negSucc 20743662032, Int.negSucc 21219817429, Int.ofNat 86473277529, Int.negSucc 136839944837, Int.ofNat 148746638912, Int.negSucc 137419174596
],
  [
    Int.ofNat 86935710343625, Int.negSucc 4973888552033, Int.negSucc 233986029183788, Int.ofNat 178840700893016, Int.ofNat 78270356351265, Int.negSucc 202813656647910, Int.ofNat 114268872886894, Int.ofNat 11242195254683,
    Int.negSucc 48948019839856, Int.ofNat 24885929391758, Int.negSucc 528729830577, Int.negSucc 5844787649748, Int.ofNat 3682556840137, Int.negSucc 1287698150131, Int.ofNat 300034079051, Int.negSucc 48364381210,
    Int.ofNat 5216183520, Int.negSucc 406116351, Int.ofNat 49059450, Int.negSucc 43863737, Int.ofNat 64884890, Int.ofNat 39052929, Int.negSucc 120913516, Int.ofNat 33864218,
    Int.ofNat 81102717, Int.negSucc 62207581, Int.negSucc 19733303, Int.ofNat 39577750, Int.negSucc 8229909, Int.negSucc 10852683, Int.ofNat 7004903, Int.negSucc 254572,
    Int.negSucc 1061396, Int.ofNat 205015, Int.ofNat 22524, Int.ofNat 439532, Int.negSucc 674609, Int.negSucc 472950, Int.ofNat 1573704, Int.ofNat 1517888,
    Int.negSucc 3921052, Int.negSucc 4582367, Int.negSucc 1570273, Int.ofNat 85831032, Int.negSucc 375894336, Int.ofNat 1225248532, Int.negSucc 2147993011, Int.negSucc 1897559018,
    Int.ofNat 20318766551, Int.negSucc 51502002213, Int.ofNat 64606139376, Int.negSucc 17465369621, Int.negSucc 89877057302, Int.ofNat 198331535029, Int.negSucc 250617819549, Int.ofNat 251954175735
]
]

private def cd_LL_l3b_c4_fst_p4 : List (List Int) := [
  [
    Int.ofNat 247106786372372, Int.negSucc 136166849531727, Int.negSucc 444024564162713, Int.ofNat 492687256683924, Int.negSucc 26653653529915, Int.negSucc 344130153221245, Int.ofNat 303903324535088, Int.negSucc 71883295203248,
    Int.negSucc 63776173021561, Int.ofNat 62387980832644, Int.negSucc 20987308717661, Int.negSucc 941982289045, Int.ofNat 3910998984179, Int.negSucc 1860214642410, Int.ofNat 508983665026, Int.negSucc 92159306098,
    Int.ofNat 11508632429, Int.negSucc 718981374, Int.ofNat 107714014, Int.negSucc 192826237, Int.negSucc 405465861, Int.ofNat 379188308, Int.ofNat 271532520, Int.negSucc 427799972,
    Int.negSucc 8735752, Int.ofNat 280288793, Int.negSucc 115429161, Int.negSucc 95366222, Int.ofNat 93127052, Int.negSucc 2474555, Int.negSucc 31118282, Int.ofNat 15359957,
    Int.ofNat 249480, Int.negSucc 3429173, Int.ofNat 1945769, Int.negSucc 666029, Int.ofNat 302604, Int.negSucc 172008, Int.negSucc 652405, Int.ofNat 707125,
    Int.ofNat 1721962, Int.negSucc 991663, Int.negSucc 5308411, Int.negSucc 2418295, Int.ofNat 51381534, Int.negSucc 262539930, Int.ofNat 1063285516, Int.negSucc 2551117380,
    Int.ofNat 2390927819, Int.ofNat 4342794466, Int.negSucc 19090413966, Int.ofNat 33244058624, Int.negSucc 33715815397, Int.ofNat 17801488736, Int.ofNat 2981263194, Int.negSucc 15845688139
],
  [
    Int.negSucc 132644974735156, Int.ofNat 17947948884816, Int.ofNat 338221468795811, Int.negSucc 271428400762498, Int.negSucc 98487251277846, Int.ofNat 289892633669590, Int.negSucc 172551187452587, Int.negSucc 8515236440542,
    Int.ofNat 68466056748804, Int.negSucc 37360890622895, Int.ofNat 2494115406082, Int.ofNat 7581256336855, Int.negSucc 5061812059453, Int.ofNat 1812143001958, Int.negSucc 428642521048, Int.ofNat 69908027301,
    Int.negSucc 7746568103, Int.ofNat 617610666, Int.negSucc 91878740, Int.ofNat 116537566, Int.negSucc 4799267, Int.negSucc 183220023, Int.ofNat 158731840, Int.ofNat 64962899,
    Int.negSucc 169782904, Int.ofNat 36476712, Int.ofNat 83426883, Int.negSucc 45913612, Int.negSucc 17163673, Int.ofNat 17510114, Int.negSucc 633502, Int.negSucc 1221888,
    Int.negSucc 621824, Int.negSucc 258796, Int.ofNat 790565, Int.negSucc 604410, Int.ofNat 362661, Int.ofNat 632621, Int.negSucc 1182359, Int.negSucc 1044094,
    Int.ofNat 1875416, Int.ofNat 2933607, Int.ofNat 4057330, Int.negSucc 53466677, Int.ofNat 213372488, Int.negSucc 649799605, Int.ofNat 844678813, Int.ofNat 2446872248,
    Int.negSucc 14041022353, Int.ofNat 30498263157, Int.negSucc 31566801137, Int.negSucc 5260062695, Int.ofNat 73542684652, Int.negSucc 134490196456, Int.ofNat 157420808877, Int.negSucc 151920376388
],
  [
    Int.negSucc 152269257189512, Int.ofNat 101317122457971, Int.ofNat 242056536879464, Int.negSucc 301265253377478, Int.ofNat 51748686627369, Int.ofNat 179111865347206, Int.negSucc 184297255669135, Int.ofNat 58934890336844,
    Int.ofNat 28749409310314, Int.negSucc 37373474780297, Int.ofNat 15756630739191, Int.negSucc 1665285712036, Int.negSucc 1473415418676, Int.ofNat 889572748945, Int.negSucc 264598065495, Int.ofNat 50337625514,
    Int.negSucc 6681185057, Int.ofNat 369516249, Int.negSucc 61795873, Int.ofNat 127488079, Int.ofNat 403226662, Int.negSucc 320968702, Int.negSucc 306099234, Int.ofNat 418688758,
    Int.ofNat 39177514, Int.negSucc 291316497, Int.ofNat 96064542, Int.ofNat 105934818, Int.negSucc 80376080, Int.negSucc 5706170, Int.ofNat 25174299, Int.negSucc 10425835,
    Int.ofNat 1119998, Int.ofNat 1609762, Int.negSucc 1983243, Int.ofNat 1103622, Int.negSucc 502755, Int.ofNat 256200, Int.ofNat 550894, Int.negSucc 826393,
    Int.negSucc 257019, Int.negSucc 210105, Int.ofNat 1209784, Int.ofNat 7645426, Int.negSucc 42311210, Int.ofNat 170550248, Int.negSucc 504815368, Int.ofNat 710787065,
    Int.ofNat 667513954, Int.negSucc 5129797934, Int.ofNat 10917778057, Int.negSucc 12154513740, Int.ofNat 4484349276, Int.ofNat 8812916935, Int.negSucc 19781824869, Int.ofNat 24359383923
],
  [
    Int.ofNat 76201031635960, Int.ofNat 1101786386065, Int.negSucc 214941182092691, Int.ofNat 157235694941738, Int.ofNat 80178180751177, Int.negSucc 188513637134649, Int.ofNat 101058110401975, Int.ofNat 14850946778864,
    Int.negSucc 46638324549528, Int.ofNat 22390339221346, Int.ofNat 338694157976, Int.negSucc 5810721725713, Int.ofNat 3520194660171, Int.negSucc 1209597980159, Int.ofNat 278450797812, Int.negSucc 44361208973,
    Int.ofNat 4855894539, Int.negSucc 428512322, Int.ofNat 76604707, Int.negSucc 106598695, Int.negSucc 12879114, Int.ofNat 204021956, Int.negSucc 158986069, Int.negSucc 92635623,
    Int.ofNat 190263672, Int.negSucc 24335223, Int.negSucc 99218220, Int.ofNat 43076317, Int.ofNat 22169635, Int.negSucc 15161062, Int.negSucc 475313, Int.negSucc 1007202,
    Int.ofNat 1525062, Int.ofNat 1201688, Int.negSucc 1492904, Int.ofNat 482165, Int.ofNat 90048, Int.negSucc 594711, Int.ofNat 531777, Int.ofNat 230155,
    Int.negSucc 8270, Int.ofNat 91916, Int.negSucc 3174989, Int.ofNat 3962590, Int.ofNat 1401949, Int.negSucc 48014024, Int.ofNat 366838586, Int.negSucc 1293647183,
    Int.ofNat 2269304334, Int.negSucc 896731506, Int.negSucc 5256861441, Int.ofNat 14581137194, Int.negSucc 20942667483, Int.ofNat 19641348947, Int.negSucc 12758055770, Int.ofNat 6666764315
],
  [
    Int.ofNat 82828700113396, Int.negSucc 59524739313086, Int.negSucc 123664963086804, Int.ofNat 163232847031143, Int.negSucc 36979713488016, Int.negSucc 89199732083193, Int.ofNat 99508624823277, Int.negSucc 35672362257931,
    Int.negSucc 13078602182342, Int.ofNat 20127755730949, Int.negSucc 9312525646267, Int.ofNat 1480922691234, Int.ofNat 563379801578, Int.negSucc 418876562328, Int.ofNat 131506267884, Int.negSucc 25761050361,
    Int.ofNat 3563964562, Int.negSucc 169726498, Int.ofNat 29712884, Int.negSucc 64803732, Int.negSucc 299763625, Int.ofNat 216615796, Int.ofNat 240394113, Int.negSucc 312389984,
    Int.negSucc 38746866, Int.ofNat 222548023, Int.negSucc 63277780, Int.negSucc 82060757, Int.ofNat 51205559, Int.ofNat 7587086, Int.negSucc 13547241, Int.ofNat 4963684,
    Int.negSucc 2398326, Int.negSucc 47469, Int.ofNat 1767491, Int.negSucc 1078101, Int.ofNat 287688, Int.negSucc 394361, Int.ofNat 170775, Int.ofNat 1303813,
    Int.negSucc 2293659, Int.negSucc 710460, Int.ofNat 1583352, Int.ofNat 21992822, Int.negSucc 113245125, Int.ofNat 390289668, Int.negSucc 820870688, Int.ofNat 116649339,
    Int.ofNat 4737973165, Int.negSucc 14535985564, Int.ofNat 21588027665, Int.negSucc 12778504226, Int.negSucc 15010891779, Int.ofNat 46877338625, Int.negSucc 65094094285, Int.ofNat 68233016778
],
  [
    Int.negSucc 11535164018240, Int.negSucc 22226945174369, Int.ofNat 72457438379467, Int.negSucc 26419947591734, Int.negSucc 57585589194443, Int.ofNat 70884117683298, Int.negSucc 19049802552062, Int.negSucc 21357851139917,
    Int.ofNat 21038782371564, Int.negSucc 5101603485487, Int.negSucc 3502995061269, Int.ofNat 3698356606181, Int.negSucc 1716867403049, Int.ofNat 508805067784, Int.negSucc 104374545201, Int.ofNat 14863409896,
    Int.negSucc 1464152409, Int.ofNat 182476078, Int.negSucc 43177702, Int.ofNat 60687809, Int.negSucc 4788675, Int.negSucc 144528698, Int.ofNat 139070805, Int.ofNat 62687989,
    Int.negSucc 159328847, Int.ofNat 28160171, Int.ofNat 77643150, Int.negSucc 37633154, Int.negSucc 12176275, Int.ofNat 9901940, Int.negSucc 2420870, Int.ofNat 3547804,
    Int.negSucc 1162017, Int.negSucc 1935917, Int.ofNat 1545359, Int.negSucc 290898, Int.negSucc 239506, Int.ofNat 508382, Int.negSucc 332071, Int.ofNat 30896,
    Int.negSucc 27293, Int.negSucc 1279928, Int.ofNat 1090057, Int.ofNat 11509142, Int.negSucc 55172102, Int.ofNat 194639648, Int.negSucc 441487272, Int.ofNat 161436001,
    Int.ofNat 2244262770, Int.negSucc 7361137565, Int.ofNat 11433042512, Int.negSucc 7631389513, Int.negSucc 6175128640, Int.ofNat 22878140243, Int.negSucc 33243346728, Int.ofNat 35715714096
],
  [
    Int.negSucc 48825757918445, Int.ofNat 30926941429262, Int.ofNat 80432593107814, Int.negSucc 96726430165255, Int.ofNat 13232906189853, Int.ofNat 60574186258694, Int.negSucc 59378171401408, Int.ofNat 17432126719546,
    Int.ofNat 10344998547861, Int.negSucc 12189871164577, Int.ofNat 4840166891998, Int.negSucc 342047001745, Int.negSucc 555237659022, Int.ofNat 308321705019, Int.negSucc 89246966197, Int.ofNat 16740882628,
    Int.negSucc 2233020455, Int.ofNat 106050832, Int.negSucc 16336185, Int.ofNat 30447738, Int.ofNat 181178791, Int.negSucc 128067175, Int.negSucc 145546949, Int.ofNat 192429492,
    Int.ofNat 22069556, Int.negSucc 136200976, Int.ofNat 36838573, Int.ofNat 49134959, Int.negSucc 26681861, Int.negSucc 5247724, Int.ofNat 5047587, Int.negSucc 1779208,
    Int.ofNat 2492293, Int.negSucc 536376, Int.negSucc 1310145, Int.ofNat 760752, Int.negSucc 39371, Int.ofNat 407032, Int.negSucc 613551, Int.negSucc 1388462,
    Int.ofNat 3262339, Int.ofNat 1557088, Int.negSucc 2075893, Int.negSucc 40194037, Int.ofNat 198829187, Int.negSucc 684979851, Int.ofNat 1437287355, Int.negSucc 143202550,
    Int.negSucc 8536128459, Int.ofNat 25864839554, Int.negSucc 38027110968, Int.ofNat 21804950447, Int.ofNat 28058374734, Int.negSucc 84933567783, Int.ofNat 117394777146, Int.negSucc 122958354072
],
  [
    Int.negSucc 18372848338268, Int.ofNat 28631628266533, Int.negSucc 473830094162, Int.negSucc 34454400041701, Int.ofNat 40151136775133, Int.negSucc 9978408477892, Int.negSucc 19446309041742, Int.ofNat 21409104870670,
    Int.negSucc 7022667353902, Int.negSucc 3180000330846, Int.ofNat 4448126220666, Int.negSucc 2292923047224, Int.ofNat 702300413708, Int.negSucc 134951818841, Int.ofNat 14360837904, Int.ofNat 14111181,
    Int.negSucc 232396434, Int.negSucc 43228297, Int.ofNat 18531456, Int.negSucc 22967487, Int.ofNat 23075492, Int.ofNat 76357135, Int.negSucc 107456633, Int.negSucc 23841524,
    Int.ofNat 110399908, Int.negSucc 31599603, Int.negSucc 47087668, Int.ofNat 30012030, Int.ofNat 1689428, Int.negSucc 5627459, Int.ofNat 4622645, Int.negSucc 4232749,
    Int.ofNat 451253, Int.ofNat 1923155, Int.negSucc 1160344, Int.ofNat 156132, Int.ofNat 168230, Int.negSucc 396027, Int.ofNat 363455, Int.ofNat 54467,
    Int.negSucc 576481, Int.ofNat 981123, Int.ofNat 276332, Int.negSucc 4854624, Int.ofNat 15864619, Int.negSucc 44455727, Int.ofNat 36135859, Int.ofNat 302081566,
    Int.negSucc 1334058456, Int.ofNat 2594593541, Int.negSucc 2221012663, Int.negSucc 1523074915, Int.ofNat 7675951062, Int.negSucc 12765827588, Int.ofNat 14423617846, Int.negSucc 13741758476
]
]

private def cd_LL_l3b_c4_fst_p5 : List (List Int) := [
  [
    Int.ofNat 30274536065674, Int.negSucc 14797369928761, Int.negSucc 57804996733474, Int.ofNat 60535776625236, Int.ofNat 738830544235, Int.negSucc 45901547433596, Int.ofNat 37568551373040, Int.negSucc 7079652400698,
    Int.negSucc 9122588040442, Int.ofNat 7860605602106, Int.negSucc 2303030946737, Int.negSucc 350000073389, Int.ofNat 579506319517, Int.negSucc 255765033599, Int.ofNat 67675620970, Int.negSucc 12007867310,
    Int.ofNat 1504565421, Int.negSucc 79923649, Int.ofNat 10730510, Int.negSucc 15197107, Int.negSucc 93058333, Int.ofNat 69232083, Int.ofNat 71160909, Int.negSucc 102130640,
    Int.negSucc 6884183, Int.ofNat 69894182, Int.negSucc 20135792, Int.negSucc 23873607, Int.ofNat 12108300, Int.ofNat 2468720, Int.negSucc 1086185, Int.ofNat 459976,
    Int.negSucc 1793390, Int.ofNat 516697, Int.ofNat 794541, Int.negSucc 424300, Int.negSucc 68255, Int.negSucc 308308, Int.ofNat 611581, Int.ofNat 1056915,
    Int.negSucc 2684010, Int.negSucc 1519615, Int.ofNat 1457850, Int.ofNat 36591509, Int.negSucc 177308738, Int.ofNat 607011038, Int.negSucc 1250225706, Int.ofNat 1472302,
    Int.ofNat 7868896151, Int.negSucc 23253187535, Int.ofNat 33531682704, Int.negSucc 18067796994, Int.negSucc 27253971769, Int.ofNat 78148440615, Int.negSucc 106666412219, Int.ofNat 111135478313
],
  [
    Int.ofNat 21908949123998, Int.negSucc 23896354251826, Int.negSucc 17973967555983, Int.ofNat 42292568992777, Int.negSucc 26753182537902, Int.negSucc 7783384738030, Int.ofNat 24930254080165, Int.negSucc 16639938238543,
    Int.ofNat 1867098172003, Int.ofNat 4595614407586, Int.negSucc 3703963029543, Int.ofNat 1425640561055, Int.negSucc 287613729615, Int.ofNat 9641391666, Int.ofNat 11777633368, Int.negSucc 3799070039,
    Int.ofNat 621185338, Int.negSucc 4986283, Int.negSucc 6228353, Int.ofNat 4043210, Int.negSucc 28406632, Int.negSucc 31177484, Int.ofNat 74088862, Int.negSucc 113778,
    Int.negSucc 66971134, Int.ofNat 28535342, Int.ofNat 23803845, Int.negSucc 21480731, Int.ofNat 3413668, Int.ofNat 3033665, Int.negSucc 4679021, Int.ofNat 3459791,
    Int.negSucc 19213, Int.negSucc 1440526, Int.ofNat 720725, Int.negSucc 87153, Int.negSucc 66542, Int.ofNat 271209, Int.negSucc 353191, Int.negSucc 137012,
    Int.ofNat 833941, Int.negSucc 413918, Int.negSucc 667667, Int.negSucc 2729684, Int.ofNat 19916984, Int.negSucc 78931067, Int.ofNat 224922019, Int.negSucc 322871699,
    Int.negSucc 248490160, Int.ofNat 2174792665, Int.negSucc 4758337139, Int.ofNat 5465798235, Int.negSucc 2376728926, Int.negSucc 3096863483, Int.ofNat 7541478262, Int.negSucc 9338308645
],
  [
    Int.negSucc 17436403524935, Int.ofNat 6314566676267, Int.ofNat 37292103085118, Int.negSucc 35149396984838, Int.negSucc 4930149837071, Int.ofNat 30637439282390, Int.negSucc 22014804195410, Int.ofNat 2200934330519,
    Int.ofNat 6614620822928, Int.negSucc 4676481368807, Int.ofNat 973175683303, Int.ofNat 485294683725, Int.negSucc 452411451033, Int.ofNat 179872660001, Int.negSucc 45198542095, Int.ofNat 7734827660,
    Int.negSucc 925859999, Int.ofNat 54662811, Int.negSucc 7014669, Int.ofNat 8122748, Int.ofNat 41710963, Int.negSucc 35076690, Int.negSucc 28185182, Int.ofNat 48208223,
    Int.negSucc 1226873, Int.negSucc 30860379, Int.ofNat 10731285, Int.ofNat 9493872, Int.negSucc 4961162, Int.negSucc 781937, Int.negSucc 189333, Int.negSucc 11670,
    Int.ofNat 1021145, Int.negSucc 346089, Int.negSucc 397274, Int.ofNat 197579, Int.ofNat 73186, Int.ofNat 190697, Int.negSucc 419598, Int.negSucc 637865,
    Int.ofNat 1670687, Int.ofNat 1029850, Int.negSucc 777554, Int.negSucc 24038462, Int.ofNat 115037366, Int.negSucc 391912286, Int.ofNat 795425123, Int.ofNat 59659354,
    Int.negSucc 5223570518, Int.ofNat 15162890419, Int.negSucc 21555328584, Int.ofNat 11057096768, Int.ofNat 18723476687, Int.negSucc 51782478498, Int.ofNat 70040981620, Int.negSucc 72687652718
],
  [
    Int.negSucc 16421673551171, Int.ofNat 16300888150087, Int.ofNat 16384863036625, Int.negSucc 31883140330682, Int.ofNat 16719180239272, Int.ofNat 8938510301295, Int.negSucc 18959226231302, Int.ofNat 11064434336901,
    Int.negSucc 365417203389, Int.negSucc 3577345344549, Int.ofNat 2526992297390, Int.negSucc 863351862728, Int.ofNat 129194043951, Int.ofNat 16561474100, Int.negSucc 13372672604, Int.ofNat 3440803254,
    Int.negSucc 523735202, Int.ofNat 13745541, Int.ofNat 1404459, Int.ofNat 2329112, Int.ofNat 24629055, Int.ofNat 8971868, Int.negSucc 47088039, Int.ofNat 9100138,
    Int.ofNat 37431505, Int.negSucc 21854118, Int.negSucc 10520409, Int.ofNat 14100538, Int.negSucc 4322341, Int.negSucc 1632344, Int.ofNat 3572534, Int.negSucc 2324916,
    Int.negSucc 106898, Int.ofNat 911611, Int.negSucc 408503, Int.ofNat 54929, Int.ofNat 10125, Int.negSucc 164518, Int.ofNat 270360, Int.ofNat 132501,
    Int.negSucc 709766, Int.ofNat 91794, Int.ofNat 569301, Int.ofNat 4979192, Int.negSucc 28220657, Int.ofNat 103960660, Int.negSucc 257045200, Int.ofNat 218345905,
    Int.ofNat 832044669, Int.negSucc 3431987025, Int.ofNat 6043633251, Int.negSucc 5213681917, Int.negSucc 706728376, Int.ofNat 8723686342, Int.negSucc 14170796572, Int.ofNat 15789745063
],
  [
    Int.ofNat 8964719817359, Int.negSucc 2215867114871, Int.negSucc 21040097694719, Int.ofNat 18202517048896, Int.ofNat 4641174622833, Int.negSucc 17715826963507, Int.ofNat 11494619398463, Int.negSucc 252666629783,
    Int.negSucc 4039002110539, Int.ofNat 2475745756669, Int.negSucc 336044795801, Int.negSucc 381833565509, Int.ofNat 287980081481, Int.negSucc 107685022640, Int.ofNat 26143112243, Int.negSucc 4358688846,
    Int.ofNat 504822625, Int.negSucc 32495220, Int.ofNat 4229648, Int.negSucc 4396952, Int.negSucc 16738094, Int.ofNat 17216283, Int.ofNat 8436511, Int.negSucc 21055664,
    Int.ofNat 3842705, Int.ofNat 11958961, Int.negSucc 5761354, Int.negSucc 2937243, Int.ofNat 1875601, Int.ofNat 78088, Int.ofNat 415801, Int.negSucc 115447,
    Int.negSucc 504234, Int.ofNat 208920, Int.ofNat 166782, Int.negSucc 80526, Int.negSucc 47773, Int.negSucc 105757, Int.ofNat 240562, Int.ofNat 334265,
    Int.negSucc 893630, Int.negSucc 569784, Int.ofNat 361964, Int.ofNat 13205095, Int.negSucc 62717334, Int.ofNat 212970965, Int.negSucc 427903545, Int.negSucc 54369920,
    Int.ofNat 2889540351, Int.negSucc 8291426992, Int.ofNat 11675836345, Int.negSucc 5786530431, Int.negSucc 10579142335, Int.ofNat 28608472049, Int.negSucc 38467900057, Int.ofNat 39816307256
],
  [
    Int.ofNat 10798183717931, Int.negSucc 10291545822697, Int.negSucc 11546187407760, Int.ofNat 21011141548245, Int.negSucc 10104616084849, Int.negSucc 6705439947182, Int.ofNat 12539087190886, Int.negSucc 6898026954357,
    Int.negSucc 38371599223, Int.ofNat 2390047784642, Int.negSucc 1596410294941, Int.ofNat 513450986682, Int.negSucc 62055742730, Int.negSucc 17203661849, Int.ofNat 9999539145, Int.negSucc 2419698957,
    Int.ofNat 361293505, Int.negSucc 11875203, Int.ofNat 129089, Int.negSucc 3355985, Int.negSucc 18410310, Int.negSucc 476279, Int.ofNat 29142365, Int.negSucc 10117627,
    Int.negSucc 20591644, Int.ofNat 15382861, Int.ofNat 4299923, Int.negSucc 8941581, Int.ofNat 3582277, Int.ofNat 913123, Int.negSucc 2404027, Int.ofNat 1442359,
    Int.ofNat 98247, Int.negSucc 537959, Int.ofNat 231101, Int.negSucc 37970, Int.ofNat 8425, Int.ofNat 93619, Int.negSucc 179056, Int.negSucc 92299,
    Int.ofNat 483102, Int.ofNat 14668, Int.negSucc 379016, Int.negSucc 4208437, Int.ofNat 22640461, Int.negSucc 81899824, Int.ofNat 194389588, Int.negSucc 129334547,
    Int.negSucc 759210548, Int.ofNat 2819452521, Int.negSucc 4712778179, Int.ofNat 3695761871, Int.ofNat 1348345505, Int.negSucc 7827654613, Int.ofNat 12032139849, Int.negSucc 13151750362
],
  [
    Int.negSucc 4472535059028, Int.ofNat 669026433596, Int.ofNat 11287419377165, Int.negSucc 9136117428010, Int.negSucc 3208687784557, Int.ofNat 9671147355182, Int.negSucc 5809134008956, Int.negSucc 247114323111,
    Int.ofNat 2286329981254, Int.negSucc 1265955374219, Int.ofNat 98269223321, Int.ofNat 246497263299, Int.negSucc 167122973628, Int.ofNat 60164735948, Int.negSucc 14273247705, Int.ofNat 2336142774,
    Int.negSucc 264428902, Int.ofNat 18215137, Int.negSucc 2461738, Int.ofNat 2481005, Int.ofNat 6624640, Int.negSucc 8741897, Int.negSucc 1579608, Int.ofNat 9328495,
    Int.negSucc 3572820, Int.negSucc 4453728, Int.ofNat 3209359, Int.ofNat 646051, Int.negSucc 744584, Int.ofNat 109901, Int.negSucc 318164, Int.ofNat 109306,
    Int.ofNat 235814, Int.negSucc 119730, Int.negSucc 63488, Int.ofNat 31259, Int.ofNat 26004, Int.ofNat 56401, Int.negSucc 127644, Int.negSucc 166074,
    Int.ofNat 449813, Int.ofNat 288745, Int.negSucc 159743, Int.negSucc 6724420, Int.ofNat 31776459, Int.negSucc 107639093, Int.ofNat 214595078, Int.ofNat 35771712,
    Int.negSucc 1479318450, Int.ofNat 4209085954, Int.negSucc 5885447714, Int.ofNat 2840014913, Int.ofNat 5498034598, Int.negSucc 14631464376, Int.ofNat 19588049804, Int.negSucc 20234177305
],
  [
    Int.negSucc 7010473589922, Int.ofNat 6571411961549, Int.ofNat 7694990433666, Int.negSucc 13651901737236, Int.ofNat 6328904747523, Int.ofNat 4568577365084, Int.negSucc 8159325784168, Int.ofNat 4379410698576,
    Int.ofNat 98566218764, Int.negSucc 1562471249836, Int.ofNat 1019992789875, Int.negSucc 319439747639, Int.ofNat 34393566212, Int.ofNat 12798013201, Int.negSucc 6803192170, Int.ofNat 1611378523,
    Int.negSucc 239540420, Int.ofNat 8510632, Int.negSucc 430460, Int.ofNat 2811176, Int.ofNat 13082345, Int.negSucc 1751624, Int.negSucc 18636311, Int.ofNat 8362939,
    Int.ofNat 12075628, Int.negSucc 10623786, Int.negSucc 1838972, Int.ofNat 5806392, Int.negSucc 2628349, Int.negSucc 556556, Int.ofNat 1589627, Int.negSucc 907573,
    Int.negSucc 68725, Int.ofNat 326254, Int.negSucc 139496, Int.ofNat 27123, Int.negSucc 11189, Int.negSucc 55199, Int.ofNat 116302, Int.ofNat 59861,
    Int.negSucc 314562, Int.negSucc 35462, Int.ofNat 241081, Int.ofNat 3026710, Int.negSucc 15928188, Int.ofNat 57159585, Int.negSucc 133129845, Int.ofNat 76937291,
    Int.ofNat 562157472, Int.negSucc 2003530408, Int.ofNat 3273389695, Int.negSucc 2450198803, Int.negSucc 1188367798, Int.ofNat 5760690716, Int.negSucc 8667247454, Int.ofNat 9399558522
]
]

private def cd_LL_l3b_c4_fst_p6 : List (List Int) := [
  [
    Int.ofNat 2750729271507, Int.negSucc 530353262334, Int.negSucc 6726911102511, Int.ofNat 5605030021874, Int.ofNat 1727754236959, Int.negSucc 5718820399602, Int.ofNat 3552213813925, Int.ofNat 48465315893,
    Int.negSucc 1329997576044, Int.ofNat 768803087429, Int.negSucc 78806164273, Int.negSucc 136474669646, Int.ofNat 96414929607, Int.negSucc 35248277373, Int.ofNat 8443326592, Int.negSucc 1392383969,
    Int.ofNat 158562385, Int.negSucc 11010206, Int.ofNat 1516955, Int.negSucc 1681762, Int.negSucc 3673741, Int.ofNat 5063348, Int.ofNat 753266, Int.negSucc 5151357,
    Int.ofNat 2070353, Int.ofNat 2408125, Int.negSucc 1862920, Int.negSucc 329028, Int.ofNat 508190, Int.negSucc 93836, Int.ofNat 116944, Int.negSucc 30927,
    Int.negSucc 112183, Int.ofNat 53901, Int.ofNat 31410, Int.negSucc 14563, Int.negSucc 13021, Int.negSucc 28751, Int.ofNat 63368, Int.ofNat 83282,
    Int.negSucc 219037, Int.negSucc 147194, Int.ofNat 61681, Int.ofNat 3361223, Int.negSucc 15747368, Int.ofNat 53073068, Int.negSucc 104154554, Int.negSucc 25792152,
    Int.ofNat 748038487, Int.negSucc 2093876616, Int.ofNat 2887420315, Int.negSucc 1318667824, Int.negSucc 2857708166, Int.ofNat 7381817295, Int.negSucc 9799767104, Int.ofNat 10083832048
],
  [
    Int.ofNat 4580754042897, Int.negSucc 4395432939731, Int.negSucc 4843977864573, Int.ofNat 8907086076632, Int.negSucc 4342297380047, Int.negSucc 2792154805998, Int.ofNat 5313983710820, Int.negSucc 2947613399884,
    Int.negSucc 2078236182, Int.ofNat 1014212227361, Int.negSucc 682769858148, Int.ofNat 221784354652, Int.negSucc 27931195989, Int.negSucc 6864696901, Int.ofNat 4159225887, Int.negSucc 1015095636,
    Int.ofNat 153911763, Int.negSucc 5279028, Int.ofNat 299808, Int.negSucc 1993563, Int.negSucc 9134862, Int.ofNat 1594194, Int.ofNat 12625366, Int.negSucc 6059411,
    Int.negSucc 7938338, Int.ofNat 7363178, Int.ofNat 1043340, Int.negSucc 3958524, Int.ofNat 1859136, Int.ofNat 379394, Int.negSucc 1094296, Int.ofNat 607063,
    Int.ofNat 52225, Int.negSucc 215942, Int.ofNat 90434, Int.negSucc 19067, Int.ofNat 10249, Int.ofNat 37042, Int.negSucc 82087, Int.negSucc 44382,
    Int.ofNat 223310, Int.ofNat 40172, Int.negSucc 162008, Int.negSucc 2313800, Int.ofNat 11954676, Int.negSucc 42559038, Int.ofNat 97197347, Int.negSucc 47466446,
    Int.negSucc 441761372, Int.ofNat 1516386974, Int.negSucc 2423250576, Int.ofNat 1728116038, Int.ofNat 1064201468, Int.negSucc 4500240865, Int.ofNat 6639078016, Int.negSucc 7145819144
],
  [
    Int.negSucc 2526863467246, Int.ofNat 1114379744100, Int.ofNat 5044023214281, Int.negSucc 5072626610169, Int.negSucc 297871053532, Int.ofNat 4051235087489, Int.negSucc 3155631317628, Int.ofNat 496290774534,
    Int.ofNat 826522897376, Int.negSucc 658645078449, Int.ofNat 170846178725, Int.ofNat 45189823260, Int.negSucc 54911281074, Int.ofNat 23123749381, Int.negSucc 5988135256, Int.ofNat 1046153839,
    Int.negSucc 125989899, Int.ofNat 7890638, Int.negSucc 1040834, Int.ofNat 1502939, Int.ofNat 3839925, Int.negSucc 3536128, Int.negSucc 2534336, Int.ofNat 4244464,
    Int.negSucc 18419, Int.negSucc 2721435, Int.ofNat 1039287, Int.ofNat 860114, Int.negSucc 676740, Int.ofNat 6166, Int.ofNat 138971, Int.negSucc 93096,
    Int.ofNat 51539, Int.ofNat 7125, Int.negSucc 32131, Int.ofNat 11179, Int.ofNat 5172, Int.ofNat 10473, Int.negSucc 21466, Int.negSucc 39347,
    Int.ofNat 82724, Int.ofNat 75125, Int.negSucc 301, Int.negSucc 1473681, Int.ofNat 6671810, Int.negSucc 22004284, Int.ofNat 40260938, Int.ofNat 25173250,
    Int.negSucc 343529010, Int.ofNat 902061860, Int.negSucc 1173243212, Int.ofNat 403534703, Int.ofNat 1445114614, Int.negSucc 3359873740, Int.ofNat 4318347123, Int.negSucc 4376043910
],
  [
    Int.negSucc 2620964205943, Int.ofNat 2778534461209, Int.ofNat 2294307818910, Int.negSucc 5063992897740, Int.ofNat 3025689351440, Int.ofNat 1092998464498, Int.negSucc 2995364923062, Int.ofNat 1913266519911,
    Int.negSucc 164266910002, Int.negSucc 560697219084, Int.ofNat 432186466367, Int.negSucc 160629973141, Int.ofNat 30131357461, Int.ofNat 37822519, Int.negSucc 1636712092, Int.ofNat 482973857,
    Int.negSucc 79998773, Int.ofNat 2033044, Int.negSucc 16377, Int.ofNat 1104215, Int.ofNat 5655431, Int.negSucc 584890, Int.negSucc 8190273, Int.ofNat 3525489,
    Int.ofNat 5355183, Int.negSucc 4611864, Int.negSucc 836859, Int.ofNat 2563342, Int.negSucc 1168012, Int.negSucc 263287, Int.ofNat 723123, Int.negSucc 393541,
    Int.negSucc 44617, Int.ofNat 143599, Int.negSucc 55309, Int.ofNat 11525, Int.negSucc 8552, Int.negSucc 26757, Int.ofNat 60053, Int.ofNat 37431,
    Int.negSucc 167065, Int.negSucc 43986, Int.ofNat 108010, Int.ofNat 1878803, Int.negSucc 9489952, Int.ofNat 33398801, Int.negSucc 74070155, Int.ofNat 26216753,
    Int.ofNat 372326299, Int.negSucc 1216468825, Int.ofNat 1884320041, Int.negSucc 1247445446, Int.negSucc 1034456167, Int.ofNat 3762572749, Int.negSucc 5409183946, Int.ofNat 5761901862
],
  [
    Int.ofNat 2678768681934, Int.negSucc 1809367571957, Int.negSucc 4210348823244, Int.ofNat 5301060139939, Int.negSucc 974697469422, Int.negSucc 3091555504563, Int.ofNat 3237796510173, Int.negSucc 1067284773658,
    Int.negSucc 480913929567, Int.ofNat 650872543442, Int.negSucc 279806485866, Int.ofNat 32401395037, Int.ofNat 24508219585, Int.negSucc 15246079442, Int.ofNat 4577776215, Int.negSucc 875957021,
    Int.ofNat 113984653, Int.negSucc 6028298, Int.ofNat 712918, Int.negSucc 1464552, Int.negSucc 4723203, Int.ofNat 2633212, Int.ofNat 4780185, Int.negSucc 4188442,
    Int.negSucc 1990075, Int.ofNat 3566104, Int.negSucc 402081, Int.negSucc 1544661, Int.ofNat 915042, Int.ofNat 92341, Int.negSucc 378257, Int.ofNat 214693,
    Int.negSucc 13542, Int.negSucc 60613, Int.ofNat 41212, Int.negSucc 11468, Int.ofNat 411, Int.ofNat 3637, Int.negSucc 10286, Int.ofNat 9857,
    Int.ofNat 14966, Int.negSucc 28691, Int.negSucc 44610, Int.ofNat 165907, Int.negSucc 349988, Int.ofNat 292037, Int.ofNat 4794669, Int.negSucc 26782417,
    Int.ofNat 65669131, Int.negSucc 74363932, Int.negSucc 27380706, Int.ofNat 255590445, Int.negSucc 494664956, Int.ofNat 592372431, Int.negSucc 525590327, Int.ofNat 417117834
],
  [
    Int.ofNat 646455758260, Int.negSucc 1095690463523, Int.ofNat 177034430832, Int.ofNat 1198986434036, Int.negSucc 1589430927850, Int.ofNat 516527321843, Int.ofNat 668566866713, Int.negSucc 825437402785,
    Int.ofNat 298698310325, Int.ofNat 107426589498, Int.negSucc 171121579755, Int.ofNat 92105749890, Int.negSucc 29457492817, Int.ofNat 6046839797, Int.negSucc 753177763, Int.ofNat 33133490,
    Int.ofNat 6964804, Int.ofNat 1074767, Int.negSucc 269568, Int.negSucc 145859, Int.negSucc 1881738, Int.negSucc 606622, Int.ofNat 3487647, Int.negSucc 716890,
    Int.negSucc 2695334, Int.ofNat 1642626, Int.ofNat 684417, Int.negSucc 1074439, Int.ofNat 408100, Int.ofNat 137354, Int.negSucc 322051, Int.ofNat 170682,
    Int.ofNat 33476, Int.negSucc 68778, Int.ofNat 19987, Int.negSucc 3298, Int.ofNat 5515, Int.ofNat 15775, Int.negSucc 34820, Int.negSucc 27820,
    Int.ofNat 101610, Int.ofNat 40000, Int.negSucc 51317, Int.negSucc 1280618, Int.ofNat 6268055, Int.negSucc 21678998, Int.ofNat 45872021, Int.negSucc 6052968,
    Int.negSucc 267027993, Int.ofNat 815515318, Int.negSucc 1205337789, Int.ofNat 701494197, Int.ofNat 868779411, Int.negSucc 2669764973, Int.ofNat 3705791196, Int.negSucc 3889529565
],
  [
    Int.negSucc 2256529271561, Int.ofNat 1929095708128, Int.ofNat 2813619459127, Int.negSucc 4416091464352, Int.ofNat 1653011409138, Int.ofNat 1828565106877, Int.negSucc 2658122204122, Int.ofNat 1247880988499,
    Int.ofNat 150362382066, Int.negSucc 517822741582, Int.ofNat 299369704114, Int.negSucc 79084166309, Int.ofNat 1088218919, Int.ofNat 6867119301, Int.negSucc 2714693427, Int.ofNat 587622216,
    Int.negSucc 83430313, Int.ofNat 3543726, Int.negSucc 340017, Int.ofNat 1130245, Int.ofNat 4454478, Int.negSucc 1507252, Int.negSucc 5443166, Int.ofNat 3382268,
    Int.ofNat 3001040, Int.negSucc 3491974, Int.negSucc 115989, Int.ofNat 1729492, Int.negSucc 896351, Int.negSucc 146450, Int.ofNat 463638, Int.negSucc 254105,
    Int.negSucc 12351, Int.ofNat 84240, Int.negSucc 40314, Int.ofNat 9908, Int.negSucc 3936, Int.negSucc 12231, Int.ofNat 28999, Int.ofNat 10835,
    Int.negSucc 74633, Int.negSucc 6381, Int.ofNat 63499, Int.ofNat 704463, Int.negSucc 3762714, Int.ofNat 13643701, Int.negSucc 32584283, Int.ofNat 22223273,
    Int.ofNat 125558666, Int.negSucc 469958872, Int.ofNat 788704758, Int.negSucc 623284549, Int.negSucc 215920529, Int.ofNat 1299488315, Int.negSucc 2007264314, Int.ofNat 2199155649
],
  [
    Int.ofNat 1122943659874, Int.negSucc 645079232964, Int.negSucc 1970290171551, Int.ofNat 2236009168339, Int.negSucc 175533479269, Int.negSucc 1513263054375, Int.ofNat 1376682935124, Int.negSucc 349662618636,
    Int.negSucc 272986487240, Int.ofNat 281394332664, Int.negSucc 99468113967, Int.negSucc 922125134, Int.ofNat 16361033810, Int.negSucc 8064938601, Int.ofNat 2238742616, Int.negSucc 409256331,
    Int.ofNat 51328886, Int.negSucc 2984318, Int.ofNat 384829, Int.negSucc 672197, Int.negSucc 1848416, Int.ofNat 1349986, Int.ofNat 1569550, Int.negSucc 1812444,
    Int.negSucc 419683, Int.ofNat 1350070, Int.negSucc 321184, Int.negSucc 518553, Int.ofNat 358967, Int.ofNat 16007, Int.negSucc 122229, Int.ofNat 70172,
    Int.negSucc 10350, Int.negSucc 16352, Int.ofNat 14855, Int.negSucc 4508, Int.negSucc 517, Int.negSucc 924, Int.ofNat 636, Int.ofNat 8499,
    Int.negSucc 8068, Int.negSucc 18230, Int.negSucc 13350, Int.ofNat 257269, Int.negSucc 1049589, Int.ofNat 3210942, Int.negSucc 4319767, Int.negSucc 11365563,
    Int.ofNat 67836359, Int.negSucc 149570713, Int.ofNat 158393148, Int.ofNat 17227630, Int.negSucc 348995380, Int.ofNat 648864009, Int.negSucc 765094478, Int.ofNat 741476976
]
]

def cd_LL_l3b_c4_fst_M : List (List Int) := cd_LL_l3b_c4_fst_p0 ++ cd_LL_l3b_c4_fst_p1 ++ cd_LL_l3b_c4_fst_p2 ++ cd_LL_l3b_c4_fst_p3 ++ cd_LL_l3b_c4_fst_p4 ++ cd_LL_l3b_c4_fst_p5 ++ cd_LL_l3b_c4_fst_p6
def cd_LL_l3b_c4_fst : List (List Int) × Nat := (cd_LL_l3b_c4_fst_M, 412137712979194)

private def cd_LL_l3b_c4_snd_p0 : List (List Int) := [
  [
    Int.ofNat 1519454, Int.negSucc 1224727, Int.ofNat 2248038, Int.ofNat 957377, Int.negSucc 648842, Int.ofNat 3684645, Int.negSucc 3831505, Int.negSucc 1049231,
    Int.ofNat 1697852, Int.negSucc 18639, Int.negSucc 297429, Int.ofNat 37404, Int.ofNat 26592, Int.negSucc 6011, Int.negSucc 1008, Int.ofNat 400,
    Int.ofNat 1, Int.negSucc 14, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2625059, Int.ofNat 4916577, Int.negSucc 5859993, Int.ofNat 8290953, Int.negSucc 5299467, Int.ofNat 8641019, Int.ofNat 615967, Int.negSucc 6096047,
    Int.ofNat 1194469, Int.ofNat 1131577, Int.negSucc 278979, Int.negSucc 122927, Int.ofNat 30850, Int.ofNat 12293, Int.negSucc 3860, Int.negSucc 524,
    Int.ofNat 275, Int.ofNat 3, Int.negSucc 12, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2966176, Int.negSucc 2541027, Int.ofNat 4674756, Int.ofNat 767346, Int.negSucc 382182, Int.ofNat 5311504, Int.negSucc 6852181, Int.negSucc 1178317,
    Int.ofNat 2881127, Int.negSucc 129513, Int.negSucc 506585, Int.ofNat 73519, Int.ofNat 46623, Int.negSucc 11548, Int.negSucc 1715, Int.ofNat 772,
    Int.negSucc 6, Int.negSucc 27, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3630636, Int.ofNat 6695872, Int.negSucc 8307782, Int.ofNat 11992740, Int.negSucc 7906507, Int.ofNat 13099291, Int.ofNat 723220, Int.negSucc 8973251,
    Int.ofNat 1795461, Int.ofNat 1642773, Int.negSucc 415286, Int.negSucc 171371, Int.ofNat 44329, Int.ofNat 16366, Int.negSucc 5133, Int.negSucc 703,
    Int.ofNat 357, Int.ofNat 5, Int.negSucc 15, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2136132, Int.negSucc 2367768, Int.ofNat 4270634, Int.negSucc 3008750, Int.ofNat 2529800, Int.negSucc 2185260, Int.negSucc 2885924, Int.ofNat 1957511,
    Int.ofNat 663906, Int.negSucc 399659, Int.negSucc 121546, Int.ofNat 56033, Int.ofNat 15597, Int.negSucc 7849, Int.negSucc 300, Int.ofNat 526,
    Int.negSucc 45, Int.negSucc 17, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 4210196, Int.ofNat 7667371, Int.negSucc 9913079, Int.ofNat 14689136, Int.negSucc 9970947, Int.ofNat 16817618, Int.ofNat 610461, Int.negSucc 11189934,
    Int.ofNat 2310653, Int.ofNat 2019243, Int.negSucc 528648, Int.negSucc 201502, Int.ofNat 54550, Int.ofNat 18196, Int.negSucc 5764, Int.negSucc 785,
    Int.ofNat 387, Int.ofNat 7, Int.negSucc 16, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 647168, Int.negSucc 798613, Int.ofNat 914118, Int.negSucc 8050479, Int.ofNat 6122951, Int.negSucc 14238474, Int.ofNat 6092455, Int.ofNat 6449487,
    Int.negSucc 3783070, Int.negSucc 666874, Int.ofNat 661288, Int.negSucc 4593, Int.negSucc 52736, Int.ofNat 3129, Int.ofNat 2801, Int.negSucc 239,
    Int.negSucc 111, Int.ofNat 13, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 842086, Int.ofNat 1485563, Int.negSucc 2391883, Int.ofNat 4193727, Int.negSucc 3195798, Int.ofNat 5820343, Int.negSucc 380856, Int.negSucc 3387171,
    Int.ofNat 877244, Int.ofNat 551182, Int.negSucc 182727, Int.negSucc 42224, Int.ofNat 15848, Int.ofNat 2745, Int.negSucc 1033, Int.negSucc 125,
    Int.ofNat 53, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3b_c4_snd_p1 : List (List Int) := [
  [
    Int.negSucc 3248918, Int.ofNat 1806654, Int.negSucc 4111093, Int.negSucc 5306771, Int.ofNat 3621976, Int.negSucc 12938301, Int.ofNat 10191981, Int.ofNat 4773475,
    Int.negSucc 4983698, Int.negSucc 273285, Int.ofNat 882680, Int.negSucc 68151, Int.negSucc 78734, Int.ofNat 12444, Int.ofNat 3716, Int.negSucc 891,
    Int.negSucc 84, Int.ofNat 36, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5328301, Int.negSucc 9750343, Int.ofNat 12037054, Int.negSucc 17044969, Int.ofNat 11105764, Int.negSucc 18290701, Int.negSucc 1569823, Int.ofNat 12928161,
    Int.negSucc 2361396, Int.negSucc 2459750, Int.ofNat 585766, Int.ofNat 262569, Int.negSucc 66335, Int.negSucc 23950, Int.ofNat 7517, Int.ofNat 996,
    Int.negSucc 509, Int.negSucc 7, Int.ofNat 21, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1867070, Int.ofNat 704443, Int.ofNat 557859, Int.ofNat 11034982, Int.negSucc 7806754, Int.ofNat 20172264, Int.negSucc 10638997, Int.negSucc 8991470,
    Int.ofNat 6125741, Int.ofNat 909064, Int.negSucc 1094532, Int.ofNat 15935, Int.ofNat 95071, Int.negSucc 6811, Int.negSucc 5426, Int.ofNat 599,
    Int.ofNat 212, Int.negSucc 32, Int.negSucc 5, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3132203, Int.ofNat 5632362, Int.negSucc 6645964, Int.ofNat 8527881, Int.negSucc 5225479, Int.ofNat 8059459, Int.ofNat 1720480, Int.negSucc 6397091,
    Int.ofNat 824773, Int.ofNat 1324655, Int.negSucc 251067, Int.negSucc 155913, Int.ofNat 33357, Int.ofNat 14614, Int.negSucc 4298, Int.negSucc 597,
    Int.ofNat 300, Int.ofNat 4, Int.negSucc 12, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 379685, Int.negSucc 958525, Int.ofNat 614846, Int.negSucc 5614461, Int.ofNat 3918472, Int.negSucc 9368779, Int.ofNat 4203209, Int.ofNat 4466068,
    Int.negSucc 2635088, Int.negSucc 515230, Int.ofNat 477138, Int.ofNat 9376, Int.negSucc 41912, Int.ofNat 1040, Int.ofNat 2673, Int.negSucc 162,
    Int.negSucc 122, Int.ofNat 12, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 896397, Int.negSucc 1553719, Int.ofNat 1770190, Int.negSucc 1948670, Int.ofNat 1089876, Int.negSucc 1454506, Int.negSucc 774252, Int.ofNat 1446552,
    Int.negSucc 42792, Int.negSucc 340996, Int.ofNat 39827, Int.ofNat 44950, Int.negSucc 7441, Int.negSucc 4284, Int.ofNat 1139, Int.ofNat 173,
    Int.negSucc 82, Int.negSucc 1, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 19291, Int.ofNat 350523, Int.negSucc 284868, Int.ofNat 1482827, Int.negSucc 1014005, Int.ofNat 2330737, Int.negSucc 940588, Int.negSucc 1165129,
    Int.ofNat 629207, Int.ofNat 146014, Int.negSucc 115776, Int.negSucc 5444, Int.ofNat 10407, Int.ofNat 99, Int.negSucc 722, Int.ofNat 23,
    Int.ofNat 35, Int.negSucc 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 158277, Int.ofNat 259515, Int.negSucc 286559, Int.ofNat 242771, Int.negSucc 111723, Int.ofNat 85312, Int.ofNat 196385, Int.negSucc 177167,
    Int.negSucc 32942, Int.ofNat 52332, Int.negSucc 260, Int.negSucc 7955, Int.ofNat 843, Int.ofNat 769, Int.negSucc 176, Int.negSucc 31,
    Int.ofNat 13, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3b_c4_snd_p2 : List (List Int) := [
  [
    Int.ofNat 6108, Int.negSucc 70999, Int.ofNat 60868, Int.negSucc 246738, Int.ofNat 164698, Int.negSucc 369297, Int.ofNat 137227, Int.ofNat 192400,
    Int.negSucc 97203, Int.negSucc 25764, Int.ofNat 18222, Int.ofNat 1309, Int.negSucc 1687, Int.negSucc 63, Int.ofNat 125, Int.negSucc 1,
    Int.negSucc 6, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 19128, Int.negSucc 28982, Int.ofNat 31059, Int.negSucc 14978, Int.ofNat 2344, Int.ofNat 13614, Int.negSucc 32326, Int.ofNat 10376,
    Int.ofNat 9783, Int.negSucc 5191, Int.negSucc 947, Int.ofNat 957, Int.negSucc 30, Int.negSucc 94, Int.ofNat 17, Int.ofNat 3,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1567, Int.ofNat 9495, Int.negSucc 8204, Int.ofNat 28439, Int.negSucc 18456, Int.ofNat 40660, Int.negSucc 14048, Int.negSucc 22060,
    Int.ofNat 10526, Int.ofNat 3137, Int.negSucc 2016, Int.negSucc 194, Int.ofNat 193, Int.ofNat 11, Int.negSucc 15, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1676, Int.ofNat 2265, Int.negSucc 2354, Int.negSucc 205, Int.ofNat 950, Int.negSucc 3691, Int.ofNat 3752, Int.ofNat 253,
    Int.negSucc 1475, Int.ofNat 333, Int.ofNat 188, Int.negSucc 82, Int.negSucc 5, Int.ofNat 8, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 197, Int.negSucc 911, Int.ofNat 778, Int.negSucc 2400, Int.ofNat 1506, Int.negSucc 3272, Int.ofNat 1052, Int.ofNat 1854,
    Int.negSucc 838, Int.negSucc 280, Int.ofNat 164, Int.ofNat 20, Int.negSucc 16, Int.negSucc 1, Int.ofNat 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 110, Int.negSucc 124, Int.ofNat 125, Int.ofNat 139, Int.negSucc 157, Int.ofNat 448, Int.negSucc 324, Int.negSucc 113,
    Int.ofNat 148, Int.negSucc 11, Int.negSucc 21, Int.ofNat 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 16, Int.ofNat 66, Int.negSucc 54, Int.ofNat 153, Int.negSucc 92, Int.ofNat 198, Int.negSucc 58, Int.negSucc 118,
    Int.ofNat 50, Int.ofNat 19, Int.negSucc 10, Int.negSucc 1, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5, Int.ofNat 4, Int.negSucc 4, Int.negSucc 15, Int.ofNat 14, Int.negSucc 36, Int.ofNat 21, Int.ofNat 12,
    Int.negSucc 11, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_LL_l3b_c4_snd_p3 : List (List Int) := [
  [
    Int.ofNat 1, Int.negSucc 3, Int.ofNat 2, Int.negSucc 7, Int.ofNat 4, Int.negSucc 9, Int.ofNat 2, Int.ofNat 5,
    Int.negSucc 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_LL_l3b_c4_snd_p4 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_LL_l3b_c4_snd_p5 : List (List Int) := [
  [
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3b_c4_snd_p6 : List (List Int) := [
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def cd_LL_l3b_c4_snd_M : List (List Int) := cd_LL_l3b_c4_snd_p0 ++ cd_LL_l3b_c4_snd_p1 ++ cd_LL_l3b_c4_snd_p2 ++ cd_LL_l3b_c4_snd_p3 ++ cd_LL_l3b_c4_snd_p4 ++ cd_LL_l3b_c4_snd_p5 ++ cd_LL_l3b_c4_snd_p6
def cd_LL_l3b_c4_snd : List (List Int) × Nat := (cd_LL_l3b_c4_snd_M, 338750581)

def cd_LL_l3b_c4 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LL_l3b_c4_fst, cd_LL_l3b_c4_snd)
theorem cert_cd_LL_l3b_c4 :
    bTube2DPairEq (fBuildCdChunk true false 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs)
      cd_LL_l3b_c4 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

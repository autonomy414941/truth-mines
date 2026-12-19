import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_Cd_l3d1

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_LHA_l3d_c2_fst_p0 : List (List Int) := [
  [
    Int.ofNat 1077696313418588, Int.negSucc 855184167673737, Int.negSucc 946154552316721, Int.ofNat 741561604032978, Int.ofNat 338979518767047, Int.negSucc 290510887042393, Int.negSucc 434000464963661, Int.ofNat 552093903692958,
    Int.negSucc 145149653749527, Int.negSucc 106503136023600, Int.ofNat 93409258512622, Int.negSucc 35680767729609, Int.ofNat 14420925224302, Int.negSucc 6032299337926, Int.ofNat 807193428574, Int.ofNat 288733501482,
    Int.negSucc 5864807021, Int.negSucc 33502371557, Int.negSucc 1389726137, Int.ofNat 1937870804, Int.negSucc 373569123, Int.negSucc 753181428, Int.negSucc 15379413, Int.ofNat 540705559,
    Int.ofNat 295689739, Int.negSucc 238656542, Int.negSucc 267941373, Int.ofNat 100746884, Int.ofNat 168445946, Int.negSucc 69298148, Int.negSucc 78074104, Int.ofNat 56245899,
    Int.ofNat 15977325, Int.negSucc 31063218, Int.ofNat 9052608, Int.ofNat 6400877, Int.negSucc 6814742, Int.ofNat 2254664, Int.ofNat 424447, Int.negSucc 842324,
    Int.ofNat 476683, Int.negSucc 161156, Int.ofNat 25394, Int.ofNat 27208, Int.negSucc 20861, Int.ofNat 5091, Int.ofNat 4848, Int.negSucc 16599,
    Int.ofNat 10959, Int.negSucc 7068, Int.ofNat 1428, Int.ofNat 9379, Int.negSucc 10640, Int.ofNat 13840, Int.negSucc 13924, Int.ofNat 8625
],
  [
    Int.ofNat 2181708609525, Int.negSucc 9183087160321, Int.negSucc 7442100484318, Int.ofNat 53747460453776, Int.negSucc 58428506340189, Int.negSucc 6590257870188, Int.ofNat 63158188396853, Int.negSucc 50999512480500,
    Int.ofNat 7613650264901, Int.ofNat 12059543497080, Int.negSucc 7099605973849, Int.ofNat 686337397426, Int.ofNat 129587995654, Int.ofNat 311780380471, Int.negSucc 128288273701, Int.negSucc 36892703468,
    Int.ofNat 16411111744, Int.ofNat 4800585071, Int.negSucc 1341080932, Int.negSucc 409602754, Int.ofNat 90982085, Int.ofNat 7467639, Int.negSucc 47900513, Int.negSucc 15605106,
    Int.ofNat 25601527, Int.ofNat 20089817, Int.negSucc 9749927, Int.negSucc 13842113, Int.ofNat 4536603, Int.ofNat 7425835, Int.negSucc 3582169, Int.negSucc 2591640,
    Int.ofNat 2470962, Int.ofNat 22694, Int.negSucc 925625, Int.ofNat 466167, Int.ofNat 33003, Int.negSucc 152279, Int.ofNat 88729, Int.negSucc 21869,
    Int.negSucc 8261, Int.ofNat 10866, Int.negSucc 4958, Int.negSucc 742, Int.ofNat 2343, Int.negSucc 635, Int.negSucc 415, Int.ofNat 1819,
    Int.negSucc 2446, Int.ofNat 2642, Int.negSucc 2731, Int.negSucc 376, Int.ofNat 4757, Int.negSucc 5594, Int.ofNat 65, Int.ofNat 8136
],
  [
    Int.negSucc 1851887038287046, Int.ofNat 1469989456296364, Int.ofNat 1625560124972796, Int.negSucc 1275724809405280, Int.negSucc 580367570795091, Int.ofNat 498954716608287, Int.ofNat 744048678773902, Int.negSucc 947097960584508,
    Int.ofNat 249048723909294, Int.ofNat 182721437216018, Int.negSucc 160262968966928, Int.ofNat 61229993040849, Int.negSucc 24766752423784, Int.ofNat 10368128535638, Int.negSucc 1388761300172, Int.negSucc 497927831156,
    Int.ofNat 11219546123, Int.ofNat 57917518207, Int.ofNat 2114661826, Int.negSucc 3384749341, Int.ofNat 678332864, Int.ofNat 1299765565, Int.ofNat 25439801, Int.negSucc 927521390,
    Int.negSucc 508734747, Int.ofNat 408397086, Int.ofNat 460469454, Int.negSucc 172093323, Int.negSucc 289452544, Int.ofNat 118557259, Int.ofNat 134240682, Int.negSucc 96432756,
    Int.negSucc 27559707, Int.ofNat 53329865, Int.negSucc 15490825, Int.negSucc 11017959, Int.ofNat 11699786, Int.negSucc 3861328, Int.negSucc 735484, Int.ofNat 1448126,
    Int.negSucc 817862, Int.ofNat 275818, Int.negSucc 43179, Int.negSucc 46668, Int.ofNat 35554, Int.negSucc 8464, Int.negSucc 8531, Int.ofNat 28564,
    Int.negSucc 18711, Int.ofNat 11721, Int.negSucc 1666, Int.negSucc 16851, Int.ofNat 18225, Int.negSucc 22467, Int.ofNat 21718, Int.negSucc 12488
],
  [
    Int.negSucc 525642813051168, Int.ofNat 438259837453526, Int.ofNat 476701801658014, Int.negSucc 508565783841209, Int.ofNat 1077430294261, Int.ofNat 158444947752547, Int.ofNat 31713725556184, Int.negSucc 122848597013655,
    Int.ofNat 48560324011717, Int.ofNat 17516390941847, Int.negSucc 25057864506875, Int.ofNat 15179997806097, Int.negSucc 7274205315936, Int.ofNat 2049181282445, Int.negSucc 42457551853, Int.negSucc 39420907876,
    Int.negSucc 39524266519, Int.ofNat 3311259566, Int.ofNat 3725954093, Int.ofNat 122737439, Int.ofNat 12884868, Int.ofNat 351085378, Int.ofNat 137842875, Int.negSucc 214048725,
    Int.negSucc 215232063, Int.ofNat 55784811, Int.ofNat 156588444, Int.negSucc 8012709, Int.negSucc 93955765, Int.ofNat 11734381, Int.ofNat 47823583, Int.negSucc 19503295,
    Int.negSucc 14798659, Int.ofNat 14836380, Int.negSucc 1665151, Int.negSucc 4424840, Int.ofNat 3177395, Int.negSucc 639210, Int.negSucc 463603, Int.ofNat 468812,
    Int.negSucc 204868, Int.ofNat 45567, Int.ofNat 2446, Int.negSucc 11029, Int.ofNat 3104, Int.negSucc 181, Int.negSucc 1617, Int.ofNat 3137,
    Int.ofNat 1637, Int.negSucc 4758, Int.ofNat 8541, Int.negSucc 4969, Int.negSucc 8319, Int.ofNat 11578, Int.ofNat 2425, Int.negSucc 22822
],
  [
    Int.ofNat 1909073865872917, Int.negSucc 1517044724866088, Int.negSucc 1676168752097421, Int.ofNat 1324540641438029, Int.ofNat 586783525979026, Int.negSucc 514611190013589, Int.negSucc 755506144350039, Int.ofNat 966417904852364,
    Int.negSucc 254944431163421, Int.negSucc 186147935098733, Int.ofNat 163799745440575, Int.negSucc 62974066582665, Int.ofNat 25574512853477, Int.negSucc 10629858461833, Int.ofNat 1399255736036, Int.ofNat 507258429086,
    Int.negSucc 6584199631, Int.negSucc 58983130264, Int.negSucc 2779825646, Int.ofNat 3428907760, Int.negSucc 639318856, Int.negSucc 1338314763, Int.negSucc 35815800, Int.ofNat 954613097,
    Int.ofNat 527663296, Int.negSucc 418882071, Int.negSucc 475808223, Int.ofNat 175880148, Int.ofNat 298856474, Int.negSucc 121332927, Int.negSucc 138783009, Int.ofNat 99078974,
    Int.ofNat 28705731, Int.negSucc 54964347, Int.ofNat 15855233, Int.ofNat 11410222, Int.negSucc 12053427, Int.ofNat 3961665, Int.ofNat 768103, Int.negSucc 1494803,
    Int.ofNat 841648, Int.negSucc 282819, Int.ofNat 44001, Int.ofNat 47809, Int.negSucc 36235, Int.ofNat 8718, Int.ofNat 8536, Int.negSucc 28941,
    Int.ofNat 18781, Int.negSucc 11896, Int.ofNat 1911, Int.ofNat 16766, Int.negSucc 18222, Int.ofNat 23255, Int.negSucc 23390, Int.ofNat 14657
],
  [
    Int.ofNat 1049769583414579, Int.negSucc 868799590857039, Int.negSucc 948477522894556, Int.ofNat 973908410807219, Int.ofNat 46076540327277, Int.negSucc 312477140852713, Int.negSucc 114435246423302, Int.ofNat 287347096481314,
    Int.negSucc 103616018199803, Int.negSucc 44703463601788, Int.ofNat 55965263881299, Int.negSucc 31038520401728, Int.ofNat 14476109077056, Int.negSucc 4330345424418, Int.ofNat 179489119540, Int.ofNat 103400924706,
    Int.ofNat 68618559860, Int.negSucc 9595255753, Int.negSucc 6920889116, Int.negSucc 38751329, Int.negSucc 30025770, Int.negSucc 697624895, Int.negSucc 241250668, Int.ofNat 442856466,
    Int.ofNat 410075416, Int.negSucc 129840810, Int.negSucc 305796419, Int.ofNat 28339605, Int.ofNat 184526875, Int.negSucc 30028578, Int.negSucc 92816685, Int.ofNat 41368410,
    Int.ofNat 27547499, Int.negSucc 29783728, Int.ofNat 4147854, Int.ofNat 8465237, Int.negSucc 6400086, Int.ofNat 1417377, Int.ofNat 849228, Int.negSucc 920025,
    Int.ofNat 418372, Int.negSucc 101398, Int.negSucc 320, Int.ofNat 22795, Int.negSucc 8527, Int.ofNat 1366, Int.ofNat 3190, Int.negSucc 7591,
    Int.negSucc 1192, Int.ofNat 6748, Int.negSucc 13600, Int.ofNat 8895, Int.ofNat 12954, Int.negSucc 16556, Int.negSucc 8943, Int.ofNat 43821
],
  [
    Int.negSucc 1858499470426166, Int.ofNat 1476298042801094, Int.ofNat 1627469868187857, Int.negSucc 1274787649588661, Int.negSucc 584262908994963, Int.ofNat 495966462196658, Int.ofNat 753653748082601, Int.negSucc 953602449160681,
    Int.ofNat 249020823127461, Int.ofNat 184787436160711, Int.negSucc 161118816029199, Int.ofNat 61322499348651, Int.negSucc 24888291925110, Int.ofNat 10470221821632, Int.negSucc 1389729749967, Int.negSucc 513915989437,
    Int.ofNat 10114257536, Int.ofNat 60516157856, Int.ofNat 2416312070, Int.negSucc 3672928022, Int.ofNat 641449816, Int.ofNat 1321296242, Int.ofNat 17597363, Int.negSucc 934668138,
    Int.negSucc 503123712, Int.ofNat 414581603, Int.ofNat 458631193, Int.negSucc 176036607, Int.negSucc 288680226, Int.ofNat 120632895, Int.ofNat 133528810, Int.negSucc 97226611,
    Int.negSucc 26984612, Int.ofNat 53413924, Int.negSucc 15740560, Int.negSucc 10920447, Int.ofNat 11724033, Int.negSucc 3901389, Int.negSucc 717710, Int.ofNat 1445541,
    Int.negSucc 819690, Int.ofNat 277585, Int.negSucc 44394, Int.negSucc 46180, Int.ofNat 35357, Int.negSucc 8221, Int.negSucc 8532, Int.ofNat 28497,
    Int.negSucc 18665, Int.ofNat 12125, Int.negSucc 2466, Int.negSucc 17081, Int.ofNat 20056, Int.negSucc 23930, Int.ofNat 19403, Int.negSucc 5803
],
  [
    Int.negSucc 1591389713073737, Int.ofNat 1311656642955695, Int.ofNat 1431255810547038, Int.negSucc 1431439775186975, Int.negSucc 118305485350880, Int.ofNat 466279077207430, Int.ofNat 228691726220697, Int.negSucc 479170318614000,
    Int.ofNat 162931018166625, Int.ofNat 78402750340041, Int.negSucc 90848068422368, Int.ofNat 47584800243414, Int.negSucc 21878130933716, Int.ofNat 6861828977909, Int.negSucc 375678955598, Int.negSucc 194942776723,
    Int.negSucc 91078025747, Int.ofNat 19817045967, Int.ofNat 9505952908, Int.negSucc 432301911, Int.ofNat 106596708, Int.ofNat 1074814471, Int.ofNat 322553280, Int.negSucc 686570727,
    Int.negSucc 597610783, Int.ofNat 215646620, Int.ofNat 454287633, Int.negSucc 55888167, Int.negSucc 275383307, Int.ofNat 52417199, Int.ofNat 137320036, Int.negSucc 65097362,
    Int.negSucc 39451150, Int.ofNat 45154285, Int.negSucc 7142117, Int.negSucc 12397390, Int.ofNat 9728800, Int.negSucc 2286982, Int.negSucc 1206672, Int.ofNat 1374430,
    Int.negSucc 640882, Int.ofNat 162976, Int.negSucc 4041, Int.negSucc 34842, Int.ofNat 14633, Int.negSucc 2394, Int.negSucc 5205, Int.ofNat 12930,
    Int.negSucc 109, Int.negSucc 7971, Int.ofNat 18143, Int.negSucc 14042, Int.negSucc 14849, Int.ofNat 20079, Int.ofNat 11934, Int.negSucc 55850
]
]

private def cd_LHA_l3d_c2_fst_p1 : List (List Int) := [
  [
    Int.ofNat 1696529337345963, Int.negSucc 1343621999258208, Int.negSucc 1480894906857025, Int.ofNat 1130687705789573, Int.ofNat 569005093138147, Int.negSucc 447357595168789, Int.negSucc 728498537490645, Int.ofNat 902488937850179,
    Int.negSucc 231634181817085, Int.negSucc 176474744725343, Int.ofNat 151494938980623, Int.negSucc 56388657608258, Int.ofNat 22678050083302, Int.negSucc 9772212891047, Int.ofNat 1342063565086, Int.ofNat 496298364416,
    Int.negSucc 18015547698, Int.negSucc 58965881544, Int.negSucc 1618956833, Int.ofNat 3692618880, Int.negSucc 613359484, Int.negSucc 1216894526, Int.ofNat 14770750, Int.ofNat 864910162,
    Int.ofNat 441526484, Int.negSucc 392791011, Int.negSucc 411865371, Int.ofNat 170492723, Int.ofNat 260340408, Int.negSucc 115331657, Int.negSucc 119390909, Int.ofNat 90567044,
    Int.ofNat 22911497, Int.negSucc 48777329, Int.ofNat 15014118, Int.ofNat 9644158, Int.negSucc 10724974, Int.ofNat 3666708, Int.ofNat 594119, Int.negSucc 1304471,
    Int.ofNat 753492, Int.negSucc 260507, Int.ofNat 43991, Int.ofNat 42371, Int.negSucc 33605, Int.ofNat 7841, Int.ofNat 7971, Int.negSucc 27011,
    Int.ofNat 18458, Int.negSucc 12871, Int.ofNat 4369, Int.ofNat 15703, Int.negSucc 21827, Int.ofNat 26020, Int.negSucc 17351, Int.negSucc 1587
],
  [
    Int.ofNat 2204251233770945, Int.negSucc 1809850882322683, Int.negSucc 1978693997285484, Int.ofNat 1937925414458431, Int.ofNat 215780581959712, Int.negSucc 641855933687195, Int.negSucc 371574172944746, Int.ofNat 708986300920963,
    Int.negSucc 232928672755306, Int.negSucc 119062371536672, Int.ofNat 132215212047787, Int.negSucc 66640970063674, Int.ofNat 30217324753624, Int.negSucc 9768804406132, Int.ofNat 632616757747, Int.ofNat 298275364120,
    Int.ofNat 112345455180, Int.negSucc 30932539121, Int.negSucc 12099305120, Int.ofNat 864302670, Int.negSucc 215067598, Int.negSucc 1489655758, Int.negSucc 407694618, Int.ofNat 965481236,
    Int.ofNat 807425034, Int.negSucc 316402322, Int.negSucc 622021770, Int.ofNat 89401695, Int.ofNat 378208507, Int.negSucc 79076270, Int.negSucc 187460925, Int.ofNat 92530812,
    Int.ofNat 52625367, Int.negSucc 62668604, Int.ofNat 10702579, Int.ofNat 16799489, Int.negSucc 13525751, Int.ofNat 3304904, Int.ofNat 1596443, Int.negSucc 1887623,
    Int.ofNat 896625, Int.negSucc 235872, Int.ofNat 9953, Int.ofNat 49143, Int.negSucc 22568, Int.ofNat 4095, Int.ofNat 7471, Int.negSucc 19527,
    Int.ofNat 2380, Int.ofNat 8583, Int.negSucc 22495, Int.ofNat 19339, Int.ofNat 16793, Int.negSucc 22511, Int.negSucc 18391, Int.ofNat 73148
],
  [
    Int.negSucc 1243275668145019, Int.ofNat 974531927232242, Int.ofNat 1068825647000574, Int.negSucc 733049322596870, Int.negSucc 516685844451830, Int.ofNat 308898934932234, Int.ofNat 651397570768586, Int.negSucc 752126538414378,
    Int.ofNat 180836819662719, Int.ofNat 151995732015834, Int.negSucc 123422816779097, Int.ofNat 42337045189320, Int.negSucc 16530897267165, Int.ofNat 7809266003057, Int.negSucc 1183393510654, Int.negSucc 451057438360,
    Int.ofNat 36704020531, Int.ofNat 55576491536, Int.negSucc 234804704, Int.negSucc 3887035092, Int.ofNat 499578927, Int.ofNat 936674827, Int.negSucc 102876342, Int.negSucc 669110864,
    Int.negSucc 268376571, Int.ofNat 331158630, Int.ofNat 280127228, Int.negSucc 154639792, Int.negSucc 180475906, Int.ofNat 100220778, Int.ofNat 79594772, Int.negSucc 71722887,
    Int.negSucc 11485036, Int.ofNat 35698766, Int.negSucc 12938482, Int.negSucc 6058811, Int.ofNat 7905766, Int.negSucc 2997978, Int.negSucc 250615, Int.ofNat 907858,
    Int.negSucc 565520, Int.ofNat 211029, Int.negSucc 42629, Int.negSucc 31082, Int.ofNat 27977, Int.negSucc 6395, Int.negSucc 6357, Int.ofNat 22415,
    Int.negSucc 17333, Int.ofNat 14645, Int.negSucc 9587, Int.negSucc 12085, Int.ofNat 27197, Int.negSucc 31542, Int.ofNat 9319, Int.ofNat 26261
],
  [
    Int.negSucc 2711031181309803, Int.ofNat 2215072885111894, Int.ofNat 2418190495746520, Int.negSucc 2286952431236764, Int.negSucc 367555000938342, Int.ofNat 771625423549150, Int.ofNat 575628476301250, Int.negSucc 964347921327901,
    Int.ofNat 298222306880424, Int.ofNat 169260626090834, Int.negSucc 175294454790207, Int.ofNat 83090820280204, Int.negSucc 37080890662034, Int.ofNat 12651512691655, Int.negSucc 979038402107, Int.negSucc 450126222711,
    Int.negSucc 115271959726, Int.ofNat 49655330976, Int.ofNat 13636295979, Int.negSucc 2141193643, Int.ofNat 289899735, Int.ofNat 1868479738, Int.ofNat 411263705, Int.negSucc 1223688443,
    Int.negSucc 938463793, Int.ofNat 433368346, Int.ofNat 743876902, Int.negSucc 140128102, Int.negSucc 455167360, Int.ofNat 113214953, Int.ofNat 222784061, Int.negSucc 119307716,
    Int.negSucc 59425738, Int.ofNat 77098549, Int.negSucc 15132987, Int.negSucc 19657313, Int.ofNat 16695759, Int.negSucc 4384653, Int.negSucc 1775930, Int.ofNat 2274170,
    Int.negSucc 1117644, Int.ofNat 311262, Int.negSucc 22912, Int.negSucc 60700, Int.ofNat 31483, Int.negSucc 6020, Int.negSucc 9530, Int.ofNat 26663,
    Int.negSucc 6907, Int.negSucc 4981, Int.ofNat 20668, Int.negSucc 23643, Int.negSucc 9695, Int.ofNat 14183, Int.ofNat 21795, Int.negSucc 68338
],
  [
    Int.ofNat 454038024384662, Int.negSucc 313229037969383, Int.negSucc 353214936494781, Int.negSucc 46479519224247, Int.ofNat 538940409569577, Int.negSucc 71724506056331, Int.negSucc 623215038586988, Int.ofNat 585165542070766,
    Int.negSucc 111461221971016, Int.negSucc 129435375836835, Int.ofNat 88321643225367, Int.negSucc 19819112419435, Int.ofNat 5508483741853, Int.negSucc 4828829414605, Int.ofNat 1184585798082, Int.ofNat 400569923941,
    Int.negSucc 106675524105, Int.negSucc 51524678640, Int.ofNat 7228431161, Int.ofNat 4140819258, Int.negSucc 627931501, Int.negSucc 410899274, Int.ofNat 326763355, Int.ofNat 348752154,
    Int.negSucc 58586551, Int.negSucc 249244332, Int.negSucc 43851443, Int.ofNat 144062137, Int.ofNat 39010496, Int.negSucc 83563055, Int.negSucc 7399815, Int.ofNat 42834423,
    Int.negSucc 11058742, Int.negSucc 13449558, Int.ofNat 10568460, Int.negSucc 636785, Int.negSucc 3148976, Int.ofNat 2060249, Int.negSucc 455534, Int.negSucc 202729,
    Int.ofNat 260379, Int.negSucc 144715, Int.ofNat 46741, Int.ofNat 15243, Int.negSucc 24052, Int.ofNat 6056, Int.ofNat 4551, Int.negSucc 18754,
    Int.ofNat 20742, Int.negSucc 21814, Int.ofNat 21374, Int.ofNat 6159, Int.negSucc 40255, Int.ofNat 47621, Int.negSucc 3183, Int.negSucc 63382
],
  [
    Int.ofNat 3694964835480819, Int.negSucc 3051603259111632, Int.negSucc 3310534913041519, Int.ofNat 3319097044141060, Int.ofNat 263830370108270, Int.negSucc 1067178554166842, Int.negSucc 537306321762679, Int.ofNat 1108663819687869,
    Int.negSucc 372710929680770, Int.negSucc 183602336275038, Int.ofNat 209821660843534, Int.negSucc 109733005736123, Int.ofNat 50908938538815, Int.negSucc 16086565181335, Int.ofNat 832436396426, Int.ofNat 496089924984,
    Int.ofNat 217038270310, Int.negSucc 53739347174, Int.negSucc 22889591446, Int.ofNat 1955275514, Int.negSucc 157484597, Int.negSucc 2561318782, Int.negSucc 730719072, Int.ofNat 1600606021,
    Int.ofNat 1368854115, Int.negSucc 509213485, Int.negSucc 1045003178, Int.ofNat 136170882, Int.ofNat 634150682, Int.negSucc 124728338, Int.negSucc 315667080, Int.ofNat 151685965,
    Int.ofNat 90027319, Int.negSucc 104370742, Int.ofNat 16920490, Int.ofNat 28451525, Int.negSucc 22499356, Int.ofNat 5341428, Int.ofNat 2762537, Int.negSucc 3170420,
    Int.ofNat 1479953, Int.negSucc 376581, Int.ofNat 11071, Int.ofNat 78319, Int.negSucc 31805, Int.ofNat 3966, Int.ofNat 12246, Int.negSucc 29098,
    Int.negSucc 904, Int.ofNat 18627, Int.negSucc 41433, Int.ofNat 34414, Int.ofNat 29606, Int.negSucc 45505, Int.negSucc 15525, Int.ofNat 104250
],
  [
    Int.negSucc 1253127635018323, Int.ofNat 1040396626869780, Int.ofNat 1103420908253794, Int.negSucc 1099184711256401, Int.negSucc 97895110334010, Int.ofNat 338786506133243, Int.ofNat 215801645668273, Int.negSucc 391249913957489,
    Int.ofNat 122008218048600, Int.ofNat 69230961747760, Int.negSucc 72512349004814, Int.ofNat 36431316515161, Int.negSucc 17340817246578, Int.ofNat 5803930117334, Int.negSucc 291344083226, Int.negSucc 244364276628,
    Int.negSucc 71524922874, Int.ofNat 31018533553, Int.ofNat 7747741910, Int.negSucc 2176937824, Int.ofNat 41582229, Int.ofNat 967639169, Int.ofNat 201229309, Int.negSucc 555825022,
    Int.negSucc 429992999, Int.ofNat 189865893, Int.ofNat 337714965, Int.negSucc 58913025, Int.negSucc 206401084, Int.ofNat 48658290, Int.ofNat 101568809, Int.negSucc 52958751,
    Int.negSucc 27595650, Int.ofNat 34739236, Int.negSucc 6480751, Int.negSucc 9049023, Int.ofNat 7516841, Int.negSucc 1898891, Int.negSucc 857895, Int.ofNat 1040544,
    Int.negSucc 493321, Int.ofNat 128362, Int.negSucc 7364, Int.negSucc 23420, Int.ofNat 8514, Int.ofNat 934, Int.negSucc 4900, Int.ofNat 9561,
    Int.ofNat 929, Int.negSucc 6041, Int.ofNat 13329, Int.negSucc 15488, Int.negSucc 1706, Int.ofNat 13811, Int.negSucc 14385, Int.ofNat 5327
],
  [
    Int.negSucc 349723738582892, Int.ofNat 221362801448554, Int.ofNat 258137209954167, Int.ofNat 172570629976113, Int.negSucc 569754226941604, Int.ofNat 38997511287784, Int.ofNat 647512297594102, Int.negSucc 586206957662271,
    Int.ofNat 106126255317278, Int.ofNat 131523246799741, Int.negSucc 87039716494377, Int.ofNat 17598834763366, Int.negSucc 4176261535071, Int.ofNat 4497248103908, Int.negSucc 1186094605121, Int.negSucc 391885862093,
    Int.ofNat 107681383570, Int.ofNat 50020881590, Int.negSucc 5800244284, Int.negSucc 3914753134, Int.ofNat 319369047, Int.ofNat 304398932, Int.negSucc 359073944, Int.negSucc 324974213,
    Int.ofNat 115034164, Int.ofNat 258825311, Int.ofNat 8938843, Int.negSucc 155473823, Int.negSucc 18697074, Int.ofNat 87915738, Int.negSucc 4001058, Int.negSucc 41555626,
    Int.ofNat 15676334, Int.ofNat 10880736, Int.negSucc 11063722, Int.ofNat 1827574, Int.ofNat 2608090, Int.negSucc 2086652, Int.ofNat 626116, Int.ofNat 96200,
    Int.negSucc 231667, Int.ofNat 147617, Int.negSucc 52564, Int.negSucc 13635, Int.ofNat 26235, Int.negSucc 8420, Int.negSucc 2622, Int.ofNat 18093,
    Int.negSucc 22533, Int.ofNat 27038, Int.negSucc 30616, Int.ofNat 849, Int.ofNat 44176, Int.negSucc 62761, Int.ofNat 20206, Int.ofNat 53004
]
]

private def cd_LHA_l3d_c2_fst_p2 : List (List Int) := [
  [
    Int.negSucc 4972601731219532, Int.ofNat 4098897409124232, Int.ofNat 4479044337530350, Int.negSucc 4493235248688837, Int.negSucc 353145235195063, Int.ofNat 1465755583995506, Int.ofNat 689311007028373, Int.negSucc 1480873523595229,
    Int.ofNat 508836934449806, Int.ofNat 240160045458315, Int.negSucc 281776317077235, Int.ofNat 148519150726650, Int.negSucc 68236068765533, Int.ofNat 21304378536844, Int.negSucc 1183427083530, Int.negSucc 586783327703,
    Int.negSucc 277771913562, Int.ofNat 58459615229, Int.ofNat 27901328403, Int.negSucc 1026490346, Int.ofNat 577562632, Int.ofNat 3349522550, Int.ofNat 1021710212, Int.negSucc 2129217995,
    Int.negSucc 1886548944, Int.ofNat 655307314, Int.ofNat 1427225283, Int.negSucc 162414785, Int.negSucc 864346719, Int.ofNat 157633226, Int.ofNat 432036071, Int.negSucc 201346350,
    Int.negSucc 125243999, Int.ofNat 141078820, Int.negSucc 21574172, Int.negSucc 39125221, Int.ofNat 30383759, Int.negSucc 7024484, Int.negSucc 3844640, Int.ofNat 4314614,
    Int.negSucc 1998450, Int.ofNat 501944, Int.negSucc 8105, Int.negSucc 109757, Int.ofNat 44893, Int.negSucc 6675, Int.negSucc 17236, Int.ofNat 40838,
    Int.ofNat 116, Int.negSucc 27753, Int.ofNat 62104, Int.negSucc 46935, Int.negSucc 50486, Int.ofNat 71948, Int.ofNat 31844, Int.negSucc 177668
],
  [
    Int.ofNat 5335739543394261, Int.negSucc 4265166788713927, Int.negSucc 4679542042982023, Int.ofNat 3811782395177645, Int.ofNat 1494279012278421, Int.negSucc 1431029784793280, Int.negSucc 1978259090959867, Int.ofNat 2580871894090531,
    Int.negSucc 687730945327379, Int.negSucc 495383982604931, Int.ofNat 440184154105323, Int.negSucc 173065379392319, Int.ofNat 71716446788117, Int.negSucc 29249604157984, Int.ofNat 3614819970612, Int.ofNat 1403852060798,
    Int.ofNat 13434048443, Int.negSucc 166213715001, Int.negSucc 9575572671, Int.ofNat 10205389597, Int.negSucc 1742197555, Int.negSucc 3834520430, Int.negSucc 169120399, Int.ofNat 2631084196,
    Int.ofNat 1507951131, Int.negSucc 1127654422, Int.negSucc 1337511374, Int.ofNat 463740036, Int.ofNat 837726309, Int.negSucc 323839510, Int.negSucc 391696181, Int.ofNat 270623954,
    Int.ofNat 84043867, Int.negSucc 152587254, Int.ofNat 42364815, Int.ofNat 32548396, Int.negSucc 33421730, Int.ofNat 10705452, Int.ofNat 2319929, Int.negSucc 4199363,
    Int.ofNat 2316102, Int.negSucc 758408, Int.ofNat 111769, Int.ofNat 128490, Int.negSucc 92026, Int.ofNat 19341, Int.ofNat 24518, Int.negSucc 76360,
    Int.ofNat 45377, Int.negSucc 24917, Int.negSucc 4640, Int.ofNat 53042, Int.negSucc 46482, Int.ofNat 46150, Int.negSucc 36476, Int.ofNat 12626
],
  [
    Int.ofNat 3534036529387917, Int.negSucc 2989566352110925, Int.negSucc 3207217610079264, Int.ofNat 3638858787534195, Int.negSucc 283451686414918, Int.negSucc 1064467987729576, Int.ofNat 54587925551186, Int.ofNat 592144033216909,
    Int.negSucc 282279918182292, Int.negSucc 66995170918201, Int.ofNat 134795991863372, Int.negSucc 97510625063113, Int.ofNat 49570057502893, Int.negSucc 12623110683297, Int.negSucc 360605321127, Int.ofNat 174873258597,
    Int.ofNat 349870671931, Int.negSucc 14080928439, Int.negSucc 32854128678, Int.negSucc 1033396603, Int.ofNat 537918530, Int.negSucc 2429452988, Int.negSucc 1106572609, Int.ofNat 1379839849,
    Int.ofNat 1522650892, Int.negSucc 302501211, Int.negSucc 1075748502, Int.ofNat 5174140, Int.ofNat 640776429, Int.negSucc 51846630, Int.negSucc 330806086, Int.ofNat 120538086,
    Int.ofNat 107248101, Int.negSucc 98609533, Int.ofNat 7749505, Int.ofNat 31117619, Int.negSucc 21013635, Int.ofNat 3684550, Int.ofNat 3423699, Int.negSucc 3202383,
    Int.ofNat 1324373, Int.negSucc 255640, Int.negSucc 34737, Int.ofNat 66172, Int.negSucc 6965, Int.negSucc 4002, Int.ofNat 8960, Int.negSucc 11216,
    Int.negSucc 23750, Int.ofNat 43209, Int.negSucc 66931, Int.ofNat 33700, Int.ofNat 68168, Int.negSucc 98448, Int.ofNat 2283, Int.ofNat 147523
],
  [
    Int.negSucc 6131833314843413, Int.ofNat 4945467587857771, Int.ofNat 5379276038102924, Int.negSucc 4602145995732484, Int.negSucc 1438664382046800, Int.ofNat 1644460508122602, Int.ofNat 2003362937226211, Int.negSucc 2731267208946447,
    Int.ofNat 746304962447040, Int.ofNat 518466127556355, Int.negSucc 471972459262181, Int.ofNat 193838179416052, Int.negSucc 82826654155690, Int.ofNat 32541867932921, Int.negSucc 3590139432143, Int.negSucc 1541795147267,
    Int.negSucc 77218655350, Int.ofNat 185936137724, Int.ofNat 14551465304, Int.negSucc 11989363056, Int.ofNat 1906996767, Int.ofNat 4523336248, Int.ofNat 352118314, Int.negSucc 2947119720,
    Int.negSucc 1815131608, Int.ofNat 1205492565, Int.ofNat 1561223891, Int.negSucc 473542466, Int.negSucc 972377580, Int.ofNat 339906065, Int.ofNat 460476276, Int.negSucc 298358571,
    Int.negSucc 105433143, Int.ofNat 173811005, Int.negSucc 44609804, Int.negSucc 38985064, Int.ofNat 37976882, Int.negSucc 11566110, Int.negSucc 3035486, Int.ofNat 4886307,
    Int.negSucc 2598979, Int.ofNat 811316, Int.negSucc 105428, Int.negSucc 139864, Int.ofNat 89791, Int.negSucc 14225, Int.negSucc 28886, Int.ofNat 79378,
    Int.negSucc 39163, Int.ofNat 12979, Int.ofNat 24181, Int.negSucc 70018, Int.ofNat 40197, Int.negSucc 17211, Int.ofNat 11, Int.ofNat 14007
],
  [
    Int.negSucc 2128840492315129, Int.ofNat 1861162560010009, Int.ofNat 1955305091833551, Int.negSucc 2555915718559459, Int.ofNat 602971819673081, Int.ofNat 663569821445075, Int.negSucc 478004836407057, Int.ofNat 17686291613701,
    Int.ofNat 106654519550646, Int.negSucc 44707857775070, Int.negSucc 28155621254370, Int.ofNat 52646436742266, Int.negSucc 30845905103432, Int.ofNat 5461187342486, Int.ofNat 1232544658787, Int.ofNat 114298182202,
    Int.negSucc 345947924161, Int.negSucc 17723988192, Int.ofNat 32527341384, Int.ofNat 2574698717, Int.negSucc 1362925842, Int.ofNat 1459693132, Int.ofNat 994192365, Int.negSucc 729911545,
    Int.negSucc 1067186367, Int.ofNat 56364148, Int.ofNat 700154055, Int.ofNat 82818775, Int.negSucc 408720637, Int.negSucc 15894179, Int.ofNat 218947155, Int.negSucc 55162352,
    Int.negSucc 79322893, Int.ofNat 58395314, Int.ofNat 1272044, Int.negSucc 21422937, Int.ofNat 12253582, Int.negSucc 1210454, Int.negSucc 2603317, Int.ofNat 2040276,
    Int.negSucc 726892, Int.ofNat 77122, Int.ofNat 51875, Int.negSucc 30793, Int.negSucc 14461, Int.ofNat 7609, Int.negSucc 1237, Int.negSucc 8355,
    Int.ofNat 33190, Int.negSucc 42753, Int.ofNat 54026, Int.negSucc 15310, Int.negSucc 68205, Int.ofNat 89944, Int.negSucc 5724, Int.negSucc 125400
],
  [
    Int.ofNat 5167985262719879, Int.negSucc 4192187797256925, Int.negSucc 4508051159096432, Int.ofNat 3927026378520784, Int.ofNat 1117820670314016, Int.negSucc 1354111256439492, Int.negSucc 1631396801609883, Int.ofNat 2233042059232539,
    Int.negSucc 606057065233702, Int.negSucc 427016571480008, Int.ofNat 386693796178139, Int.negSucc 160487916783157, Int.ofNat 70131876926635, Int.negSucc 27471118281682, Int.ofNat 2801088868543, Int.ofNat 1371390375646,
    Int.ofNat 91591349010, Int.negSucc 171470852953, Int.negSucc 14682826773, Int.ofNat 12156184034, Int.negSucc 1420350805, Int.negSucc 3980345163, Int.negSucc 299140474, Int.ofNat 2476664130,
    Int.ofNat 1512822956, Int.negSucc 1009343851, Int.negSucc 1301950917, Int.ofNat 396457145, Int.ofNat 811237223, Int.negSucc 284124293, Int.negSucc 384284667, Int.ofNat 249205810,
    Int.ofNat 87959588, Int.negSucc 145101605, Int.ofNat 37209683, Int.ofNat 32588545, Int.negSucc 31707420, Int.ofNat 9616438, Int.ofNat 2576068, Int.negSucc 4091436,
    Int.ofNat 2157112, Int.negSucc 663984, Int.ofNat 86166, Int.ofNat 110547, Int.negSucc 66971, Int.ofNat 6507, Int.ofNat 24974, Int.negSucc 62888,
    Int.ofNat 27238, Int.negSucc 6440, Int.negSucc 24251, Int.ofNat 65484, Int.negSucc 40458, Int.ofNat 6845, Int.ofNat 37022, Int.negSucc 72647
],
  [
    Int.ofNat 1374287585253063, Int.negSucc 1237184284146858, Int.negSucc 1270671046009513, Int.ofNat 1850999084169744, Int.negSucc 634786476583654, Int.negSucc 433860176001641, Int.ofNat 554265636355228, Int.negSucc 222777594456402,
    Int.negSucc 30734891396941, Int.ofNat 75979794763614, Int.negSucc 11929222845500, Int.negSucc 30670922977479, Int.ofNat 20728604096368, Int.negSucc 2315750465632, Int.negSucc 1452733839418, Int.negSucc 194889796268,
    Int.ofNat 320626859324, Int.ofNat 25573402503, Int.negSucc 32111339948, Int.negSucc 2759564865, Int.ofNat 1950634087, Int.negSucc 927270817, Int.negSucc 837070970, Int.ofNat 431618363,
    Int.ofNat 759804398, Int.ofNat 15659146, Int.negSucc 476195304, Int.negSucc 90025058, Int.ofNat 273945044, Int.ofNat 31073798, Int.negSucc 150175192, Int.ofNat 27770754,
    Int.ofNat 57893058, Int.negSucc 37277102, Int.negSucc 3484816, Int.ofNat 15015834, Int.negSucc 7715474, Int.ofNat 332111, Int.ofNat 1915150, Int.negSucc 1362480,
    Int.ofNat 434225, Int.negSucc 13885, Int.negSucc 46171, Int.ofNat 13544, Int.ofNat 18984, Int.negSucc 6143, Int.negSucc 3697, Int.ofNat 15550,
    Int.negSucc 32323, Int.ofNat 33285, Int.negSucc 34370, Int.ofNat 397, Int.ofNat 56411, Int.negSucc 61913, Int.negSucc 8535, Int.ofNat 110021
],
  [
    Int.negSucc 3736023560086604, Int.ofNat 3044951051440334, Int.ofNat 3226097396920939, Int.negSucc 2819064172189055, Int.negSucc 790461110831718, Int.ofNat 939184286506366, Int.ofNat 1205797812373609, Int.negSucc 1613301002036196,
    Int.ofNat 425474146895968, Int.ofNat 314732989779185, Int.negSucc 277956656460823, Int.ofNat 114147865796453, Int.negSucc 50904989837802, Int.ofNat 20322073717229, Int.negSucc 1965632922254, Int.negSucc 1111346400573,
    Int.negSucc 72361675425, Int.ofNat 144927114261, Int.ofNat 11485123389, Int.negSucc 11357428888, Int.ofNat 935167086, Int.ofNat 3055088119, Int.ofNat 157274868, Int.negSucc 1805755692,
    Int.negSucc 1043773912, Int.ofNat 750622833, Int.ofNat 915279796, Int.negSucc 302739145, Int.negSucc 572667192, Int.ofNat 213138002, Int.ofNat 269484818, Int.negSucc 181517738,
    Int.negSucc 59459569, Int.ofNat 103637206, Int.negSucc 27769727, Int.negSucc 22690084, Int.ofNat 22686463, Int.negSucc 7030159, Int.negSucc 1762689, Int.ofNat 2904230,
    Int.negSucc 1538518, Int.ofNat 475209, Int.negSucc 66341, Int.negSucc 73611, Int.ofNat 42906, Int.negSucc 188, Int.negSucc 19117, Int.ofNat 43793,
    Int.negSucc 17145, Int.ofNat 3818, Int.ofNat 17416, Int.negSucc 53928, Int.ofNat 42101, Int.negSucc 5304, Int.negSucc 62624, Int.ofNat 122929
]
]

private def cd_LHA_l3d_c2_fst_p3 : List (List Int) := [
  [
    Int.negSucc 963582368843365, Int.ofNat 882987749239760, Int.ofNat 884825669620189, Int.negSucc 1358665599268135, Int.ofNat 531570556933510, Int.ofNat 294019007992786, Int.negSucc 462519178978998, Int.ofNat 227463600248304,
    Int.ofNat 4838647155550, Int.negSucc 67459221863470, Int.ofNat 18863529424100, Int.ofNat 20232726785671, Int.negSucc 15068846268641, Int.ofNat 1282641400253, Int.ofNat 1322889193431, Int.ofNat 157691410387,
    Int.negSucc 277121445801, Int.negSucc 19100944085, Int.ofNat 29875162317, Int.ofNat 1933112858, Int.negSucc 2172756811, Int.ofNat 658940593, Int.ofNat 653383584, Int.negSucc 307185856,
    Int.negSucc 537172224, Int.negSucc 8557066, Int.ofNat 333665365, Int.ofNat 62463585, Int.negSucc 191062514, Int.negSucc 22522884, Int.ofNat 105050912, Int.negSucc 18820218,
    Int.negSucc 40804533, Int.ofNat 25946793, Int.ofNat 2600406, Int.negSucc 10512927, Int.ofNat 5340417, Int.negSucc 200140, Int.negSucc 1344376, Int.ofNat 947393,
    Int.negSucc 294140, Int.ofNat 3653, Int.ofNat 31791, Int.negSucc 5382, Int.negSucc 16556, Int.ofNat 3848, Int.ofNat 5869, Int.negSucc 16008,
    Int.ofNat 26904, Int.negSucc 22022, Int.ofNat 16561, Int.ofNat 7918, Int.negSucc 39260, Int.ofNat 32666, Int.ofNat 18071, Int.negSucc 84395
],
  [
    Int.ofNat 2423810246546932, Int.negSucc 1984230075779950, Int.negSucc 2063558819873425, Int.ofNat 1790776535656392, Int.ofNat 523032721915574, Int.negSucc 574239477859401, Int.negSucc 830791149290884, Int.ofNat 1067779449423053,
    Int.negSucc 269011368363615, Int.negSucc 214337818301658, Int.ofNat 182078136687496, Int.negSucc 72765404667247, Int.ofNat 33114399974397, Int.negSucc 13713826916402, Int.ofNat 1293629674148, Int.ofNat 838170403735,
    Int.ofNat 41744772002, Int.negSucc 113770084088, Int.negSucc 6972070015, Int.ofNat 9723703088, Int.negSucc 648342162, Int.negSucc 2138814058, Int.negSucc 30053602, Int.ofNat 1188641676,
    Int.ofNat 626578331, Int.negSucc 510273615, Int.negSucc 568782994, Int.ofNat 214035010, Int.ofNat 358506482, Int.negSucc 147073065, Int.negSucc 166703289, Int.ofNat 119725263,
    Int.ofNat 34313012, Int.negSucc 66178794, Int.ofNat 19037939, Int.ofNat 13846212, Int.negSucc 14532526, Int.ofNat 4673458, Int.ofNat 1033773, Int.negSucc 1833114,
    Int.ofNat 983456, Int.negSucc 307696, Int.ofNat 47793, Int.ofNat 42941, Int.negSucc 24017, Int.negSucc 3724, Int.ofNat 13842, Int.negSucc 28047,
    Int.ofNat 10042, Int.negSucc 2259, Int.negSucc 11423, Int.ofNat 41861, Int.negSucc 39752, Int.ofNat 3870, Int.ofNat 73488, Int.negSucc 144371
],
  [
    Int.ofNat 723678222625165, Int.negSucc 664638279673254, Int.negSucc 654640036401437, Int.ofNat 1000903346107387, Int.negSucc 388286308625882, Int.negSucc 207716282496280, Int.ofNat 323068076199699, Int.negSucc 158145629727678,
    Int.negSucc 1816620949877, Int.ofNat 46050900085795, Int.negSucc 12721145643459, Int.negSucc 15272899117606, Int.ofNat 11564740828948, Int.negSucc 1099046991321, Int.negSucc 1048784479078, Int.negSucc 91898079614,
    Int.ofNat 224843759195, Int.ofNat 9970724631, Int.negSucc 25955592364, Int.negSucc 1033792223, Int.ofNat 2082322165, Int.negSucc 506335979, Int.negSucc 481618094, Int.ofNat 253456136,
    Int.ofNat 378078184, Int.negSucc 19304026, Int.negSucc 240192577, Int.negSucc 30098244, Int.ofNat 138175795, Int.ofNat 8591603, Int.negSucc 74873999, Int.ofNat 16882592,
    Int.ofNat 27996026, Int.negSucc 19495324, Int.negSucc 957240, Int.ofNat 7367797, Int.negSucc 4025728, Int.ofNat 313168, Int.ofNat 908416, Int.negSucc 683445,
    Int.ofNat 225402, Int.negSucc 12063, Int.negSucc 17583, Int.ofNat 2314, Int.ofNat 11672, Int.negSucc 1655, Int.negSucc 6224, Int.ofNat 13321,
    Int.negSucc 20133, Int.ofNat 12405, Int.negSucc 3886, Int.negSucc 11412, Int.ofNat 23944, Int.negSucc 10279, Int.negSucc 23250, Int.ofNat 60893
],
  [
    Int.negSucc 1378322874452497, Int.ofNat 1134923523476540, Int.ofNat 1142078822662917, Int.negSucc 964028030673954, Int.negSucc 325414297325257, Int.ofNat 289024545220132, Int.ofNat 540757670871265, Int.negSucc 643970404804575,
    Int.ofNat 148104199359680, Int.ofNat 135775645688984, Int.negSucc 107474892927366, Int.ofNat 40382389462540, Int.negSucc 18939829935340, Int.ofNat 8415219623039, Int.negSucc 776585921267, Int.negSucc 603071500628,
    Int.negSucc 17899783372, Int.ofNat 85592112941, Int.ofNat 3891913661, Int.negSucc 7954710023, Int.ofNat 337794816, Int.ofNat 1369196279, Int.negSucc 65805676, Int.negSucc 701442217,
    Int.negSucc 296391094, Int.ofNat 323187334, Int.ofNat 295117036, Int.negSucc 145723313, Int.negSucc 189307919, Int.ofNat 95752613, Int.ofNat 85340428, Int.negSucc 71250649,
    Int.negSucc 14265475, Int.ofNat 36659203, Int.negSucc 12257577, Int.negSucc 6813531, Int.ofNat 8104488, Int.negSucc 2840816, Int.negSucc 438939, Int.ofNat 982796,
    Int.negSucc 548834, Int.ofNat 179407, Int.negSucc 34355, Int.negSucc 19722, Int.ofNat 10858, Int.ofNat 5315, Int.negSucc 8963, Int.ofNat 15833,
    Int.negSucc 5374, Int.ofNat 2673, Int.ofNat 4066, Int.negSucc 29251, Int.ofNat 36820, Int.negSucc 7141, Int.negSucc 70758, Int.ofNat 145862
],
  [
    Int.negSucc 552727406737193, Int.ofNat 503834242930958, Int.ofNat 489284809817298, Int.negSucc 716384567455008, Int.ofNat 250253785920516, Int.ofNat 145172648562829, Int.negSucc 187544199109084, Int.ofNat 77844589195725,
    Int.ofNat 5152023008091, Int.negSucc 23886924454373, Int.ofNat 3941921039646, Int.ofNat 12252923097942, Int.negSucc 8969684043907, Int.ofNat 1140467787061, Int.ofNat 764326358527, Int.ofNat 28243111105,
    Int.negSucc 175183838980, Int.negSucc 1547642654, Int.ofNat 21880294790, Int.ofNat 257600336, Int.negSucc 1903759653, Int.ofNat 396874723, Int.ofNat 332185016, Int.negSucc 222377192,
    Int.negSucc 253611750, Int.ofNat 48257570, Int.ofNat 169836579, Int.ofNat 781688, Int.negSucc 98906281, Int.ofNat 4819278, Int.ofNat 51958443, Int.negSucc 16814189,
    Int.negSucc 17787349, Int.ofNat 14985244, Int.negSucc 656094, Int.negSucc 4932723, Int.ofNat 3122735, Int.negSucc 469379, Int.negSucc 558124, Int.ofNat 487702,
    Int.negSucc 182194, Int.ofNat 24022, Int.ofNat 5216, Int.negSucc 1007, Int.negSucc 6649, Int.negSucc 284, Int.ofNat 6022, Int.negSucc 10050,
    Int.ofNat 13712, Int.negSucc 4376, Int.negSucc 5807, Int.ofNat 13176, Int.negSucc 11084, Int.negSucc 7435, Int.ofNat 26822, Int.negSucc 41350
],
  [
    Int.ofNat 616213494945284, Int.negSucc 512980682004038, Int.negSucc 474321208847751, Int.ofNat 358300854000569, Int.ofNat 190320359507868, Int.negSucc 85843445141497, Int.negSucc 332791162319263, Int.ofNat 340842989612922,
    Int.negSucc 62534282444041, Int.negSucc 79005489793909, Int.ofNat 54111213836223, Int.negSucc 17156712441491, Int.ofNat 8589951215441, Int.negSucc 4517305991216, Int.ofNat 414771021030, Int.ofNat 417730851673,
    Int.negSucc 184267164, Int.negSucc 62442973504, Int.negSucc 1746009472, Int.ofNat 6318269067, Int.negSucc 88756035, Int.negSucc 780798498, Int.ofNat 130881530, Int.ofNat 347462550,
    Int.ofNat 59273370, Int.negSucc 187674113, Int.negSucc 98082485, Int.ofNat 96139294, Int.ofNat 67356642, Int.negSucc 58539456, Int.negSucc 26710549, Int.ofNat 36194087,
    Int.negSucc 138964, Int.negSucc 15356533, Int.ofNat 7351015, Int.ofNat 1739118, Int.negSucc 3462997, Int.ofNat 1521564, Int.ofNat 4185, Int.negSucc 367263,
    Int.ofNat 236686, Int.negSucc 88559, Int.ofNat 24945, Int.ofNat 3728, Int.negSucc 2450, Int.negSucc 5552, Int.ofNat 5084, Int.negSucc 7229,
    Int.ofNat 2605, Int.negSucc 3752, Int.ofNat 2368, Int.ofNat 18455, Int.negSucc 33523, Int.ofNat 11375, Int.ofNat 61871, Int.negSucc 136268
],
  [
    Int.ofNat 361046111532649, Int.negSucc 330804318446028, Int.negSucc 305606283616322, Int.ofNat 438121670847609, Int.negSucc 144809846850169, Int.negSucc 76809821667428, Int.ofNat 85342818286404, Int.negSucc 29959462144421,
    Int.negSucc 1541975616997, Int.ofNat 8441739905279, Int.negSucc 122246003608, Int.negSucc 8034430772221, Int.ofNat 6120426257266, Int.negSucc 974981316334, Int.negSucc 542798130791, Int.ofNat 25238718411,
    Int.ofNat 129973688919, Int.negSucc 6101178962, Int.negSucc 17841149241, Int.ofNat 552906274, Int.ofNat 1708041238, Int.negSucc 287981445, Int.negSucc 195259982, Int.ofNat 172813470,
    Int.ofNat 131152605, Int.negSucc 63250610, Int.negSucc 96463773, Int.ofNat 20524347, Int.ofNat 57234542, Int.negSucc 13630908, Int.negSucc 28509957, Int.ofNat 14371146,
    Int.ofNat 8132928, Int.negSucc 9700550, Int.ofNat 1683526, Int.ofNat 2528534, Int.negSucc 2041839, Int.ofNat 506648, Int.ofNat 237201, Int.negSucc 281622,
    Int.ofNat 123253, Int.negSucc 26661, Int.ofNat 4255, Int.negSucc 1575, Int.ofNat 3673, Int.ofNat 1177, Int.negSucc 5673, Int.ofNat 7789,
    Int.negSucc 8736, Int.negSucc 1777, Int.ofNat 13132, Int.negSucc 13678, Int.negSucc 370, Int.ofNat 20597, Int.negSucc 24514, Int.ofNat 17080
],
  [
    Int.negSucc 150164506775773, Int.ofNat 130647955712440, Int.ofNat 75811788214235, Int.negSucc 5067668500288, Int.negSucc 99009659644220, Int.negSucc 26246593913441, Int.ofNat 184044218647427, Int.negSucc 144217177091786,
    Int.ofNat 11935598477087, Int.ofNat 39992678308496, Int.negSucc 20269515579038, Int.ofNat 3160000749361, Int.negSucc 2160441716779, Int.ofNat 1960838162553, Int.negSucc 202926096868, Int.negSucc 268972454590,
    Int.ofNat 15232082389, Int.ofNat 42418877205, Int.negSucc 632646631, Int.negSucc 4661633899, Int.ofNat 80818156, Int.ofNat 383900146, Int.negSucc 150278263, Int.negSucc 118706337,
    Int.ofNat 65174691, Int.ofNat 90009910, Int.negSucc 13136725, Int.negSucc 55620606, Int.ofNat 2454858, Int.ofNat 30691717, Int.negSucc 5885631, Int.negSucc 13261842,
    Int.ofNat 7021091, Int.ofNat 2542798, Int.negSucc 3746040, Int.ofNat 976500, Int.ofNat 655912, Int.negSucc 627205, Int.ofNat 199360, Int.ofNat 12227,
    Int.negSucc 46861, Int.ofNat 29354, Int.negSucc 15771, Int.ofNat 4482, Int.negSucc 2271, Int.ofNat 5356, Int.negSucc 3026, Int.ofNat 2411,
    Int.negSucc 997, Int.ofNat 2890, Int.negSucc 3217, Int.negSucc 12310, Int.ofNat 26758, Int.negSucc 8636, Int.negSucc 52974, Int.ofNat 115692
]
]

private def cd_LHA_l3d_c2_fst_p4 : List (List Int) := [
  [
    Int.negSucc 151728988814321, Int.ofNat 147810031734135, Int.ofNat 109514116216183, Int.negSucc 176094129466849, Int.ofNat 76730578256333, Int.ofNat 7317291072338, Int.negSucc 24993385601748, Int.ofNat 19052876084927,
    Int.negSucc 8536719405252, Int.negSucc 1341025972434, Int.ofNat 1744623902131, Int.ofNat 2751971054100, Int.negSucc 3041879696574, Int.ofNat 549265598792, Int.ofNat 388665433160, Int.negSucc 56452735228,
    Int.negSucc 89576402837, Int.ofNat 11004833269, Int.ofNat 13725758390, Int.negSucc 1176032727, Int.negSucc 1472055853, Int.ofNat 169174689, Int.ofNat 80108689, Int.negSucc 102296957,
    Int.negSucc 18739750, Int.ofNat 60019643, Int.ofNat 24022237, Int.negSucc 30660187, Int.negSucc 15248999, Int.ofNat 16285818, Int.ofNat 5861785, Int.negSucc 9187377,
    Int.ofNat 255668, Int.ofNat 3799202, Int.negSucc 1940307, Int.negSucc 305675, Int.ofNat 811456, Int.negSucc 400706, Int.ofNat 31865, Int.ofNat 74690,
    Int.negSucc 50016, Int.ofNat 19027, Int.negSucc 9765, Int.ofNat 4949, Int.negSucc 2640, Int.negSucc 1180, Int.ofNat 5169, Int.negSucc 6507,
    Int.ofNat 5280, Int.ofNat 5611, Int.negSucc 17306, Int.ofNat 13025, Int.ofNat 8829, Int.negSucc 27810, Int.ofNat 18027, Int.ofNat 6518
],
  [
    Int.negSucc 63951230123367, Int.ofNat 46274781316174, Int.ofNat 95124044146345, Int.negSucc 129986148926696, Int.ofNat 38565328603978, Int.ofNat 62989295659833, Int.negSucc 81728107823127, Int.ofNat 33361297563550,
    Int.ofNat 10513040199610, Int.negSucc 15337981981233, Int.ofNat 2278742704021, Int.ofNat 3102245377668, Int.negSucc 871246498184, Int.negSucc 533260578961, Int.ofNat 89975138723, Int.ofNat 152877082087,
    Int.negSucc 22324162073, Int.negSucc 25504903752, Int.ofNat 2375466988, Int.ofNat 3046767656, Int.negSucc 182485314, Int.negSucc 153559476, Int.ofNat 126809181, Int.negSucc 1420906,
    Int.negSucc 95686397, Int.negSucc 26719439, Int.ofNat 52355513, Int.ofNat 24186867, Int.negSucc 28500175, Int.negSucc 11404370, Int.ofNat 16716845, Int.ofNat 794929,
    Int.negSucc 7711845, Int.ofNat 3076995, Int.ofNat 1313152, Int.negSucc 1731858, Int.ofNat 597547, Int.ofNat 103624, Int.negSucc 214001, Int.ofNat 124290,
    Int.negSucc 39649, Int.ofNat 2844, Int.ofNat 7312, Int.negSucc 6590, Int.ofNat 4133, Int.negSucc 4728, Int.ofNat 2147, Int.negSucc 299,
    Int.ofNat 12, Int.negSucc 748, Int.ofNat 486, Int.ofNat 9182, Int.negSucc 17590, Int.ofNat 1780, Int.ofNat 42886, Int.negSucc 86203
],
  [
    Int.negSucc 3685724408367, Int.negSucc 11515759361984, Int.ofNat 30660732269967, Int.negSucc 5700685763637, Int.negSucc 35034555798533, Int.ofNat 37457641935092, Int.negSucc 3940602756585, Int.negSucc 20486138405121,
    Int.ofNat 15642818514528, Int.negSucc 847353437614, Int.negSucc 4102432217424, Int.ofNat 1172813973711, Int.ofNat 681395391567, Int.negSucc 130600893995, Int.negSucc 268718284849, Int.ofNat 60794125601,
    Int.ofNat 56039322529, Int.negSucc 11618964559, Int.negSucc 9713367475, Int.ofNat 1323525359, Int.ofNat 1166614928, Int.negSucc 66585611, Int.negSucc 5948684, Int.ofNat 40398948,
    Int.negSucc 51549354, Int.negSucc 46441539, Int.ofNat 24170307, Int.ofNat 30677310, Int.negSucc 13091036, Int.negSucc 14485804, Int.ofNat 8901103, Int.ofNat 4137173,
    Int.negSucc 5187202, Int.ofNat 524035, Int.ofNat 1678630, Int.negSucc 1087447, Int.ofNat 98579, Int.ofNat 251377, Int.negSucc 185927, Int.ofNat 65291,
    Int.negSucc 5564, Int.negSucc 9588, Int.ofNat 11184, Int.negSucc 6670, Int.ofNat 2057, Int.ofNat 992, Int.negSucc 4356, Int.ofNat 5278,
    Int.negSucc 2867, Int.negSucc 6968, Int.ofNat 17528, Int.negSucc 11312, Int.negSucc 12197, Int.ofNat 28243, Int.negSucc 12301, Int.negSucc 18451
],
  [
    Int.ofNat 117992025112574, Int.negSucc 92296724801710, Int.negSucc 126391694097020, Int.ofNat 137969958165227, Int.negSucc 5661697361680, Int.negSucc 58159953093928, Int.ofNat 23288061068934, Int.ofNat 14483620278757,
    Int.negSucc 15484974296723, Int.ofNat 2577344376000, Int.ofNat 4610491371738, Int.negSucc 4423096397087, Int.ofNat 1659414929457, Int.negSucc 89279423030, Int.negSucc 29093805684, Int.negSucc 73582276443,
    Int.ofNat 19664754440, Int.ofNat 13146985921, Int.negSucc 2571104106, Int.negSucc 1719061558, Int.ofNat 201727972, Int.ofNat 39449883, Int.negSucc 84961026, Int.ofNat 42808042,
    Int.ofNat 78905157, Int.negSucc 3488655, Int.negSucc 51002085, Int.negSucc 5997986, Int.ofNat 29360099, Int.ofNat 1296168, Int.negSucc 15655033, Int.ofNat 3809558,
    Int.ofNat 5715022, Int.negSucc 4156585, Int.negSucc 73691, Int.ofNat 1488855, Int.negSucc 862523, Int.ofNat 112844, Int.ofNat 153952, Int.negSucc 135037,
    Int.ofNat 58892, Int.negSucc 13912, Int.negSucc 2021, Int.ofNat 5561, Int.negSucc 3899, Int.ofNat 3490, Int.negSucc 1455, Int.negSucc 450,
    Int.ofNat 437, Int.negSucc 587, Int.ofNat 1327, Int.negSucc 6317, Int.ofNat 9613, Int.ofNat 2284, Int.negSucc 29828, Int.ofNat 54824
],
  [
    Int.ofNat 69860867763955, Int.negSucc 49568294785632, Int.negSucc 84216468586269, Int.ofNat 81487364141325, Int.ofNat 10927491322144, Int.negSucc 48470986007770, Int.ofNat 13926182711710, Int.ofNat 18011200013563,
    Int.negSucc 15521219080876, Int.ofNat 1277401916828, Int.ofNat 4412584300841, Int.negSucc 2606752860100, Int.ofNat 470000718635, Int.negSucc 90725809226, Int.ofNat 165756549951, Int.negSucc 47575430799,
    Int.negSucc 30844228692, Int.ofNat 9082439212, Int.ofNat 6098835975, Int.negSucc 1066558269, Int.negSucc 807507177, Int.ofNat 5476162, Int.negSucc 25015217, Int.negSucc 5261054,
    Int.ofNat 70244906, Int.ofNat 30734802, Int.negSucc 39483728, Int.negSucc 24112519, Int.ofNat 22367748, Int.ofNat 10588565, Int.negSucc 13281584, Int.negSucc 1080305,
    Int.ofNat 6167298, Int.negSucc 2257157, Int.negSucc 1203550, Int.ofNat 1448507, Int.negSucc 466832, Int.negSucc 133672, Int.ofNat 212318, Int.negSucc 111313,
    Int.ofNat 28116, Int.ofNat 3563, Int.negSucc 9440, Int.ofNat 5990, Int.negSucc 1329, Int.negSucc 803, Int.ofNat 3188, Int.negSucc 3717,
    Int.ofNat 1259, Int.ofNat 6166, Int.negSucc 14158, Int.ofNat 8519, Int.ofNat 10910, Int.negSucc 22820, Int.ofNat 8210, Int.ofNat 18334
],
  [
    Int.negSucc 98226027538968, Int.ofNat 77889036597993, Int.ofNat 97599930380380, Int.negSucc 98949574896985, Int.negSucc 5603333058060, Int.ofNat 39443272717543, Int.ofNat 525252513535, Int.negSucc 24000540759342,
    Int.ofNat 12324141546549, Int.ofNat 1876345460999, Int.negSucc 5225864068985, Int.ofNat 3474844305894, Int.negSucc 1384069693135, Int.ofNat 242975348161, Int.ofNat 928455505, Int.ofNat 28548953159,
    Int.negSucc 12541324130, Int.negSucc 5628545713, Int.ofNat 1771927258, Int.ofNat 817762118, Int.negSucc 136375132, Int.ofNat 5773972, Int.ofNat 47091716, Int.negSucc 41574861,
    Int.negSucc 50636754, Int.ofNat 10792242, Int.ofNat 35403709, Int.negSucc 820987, Int.negSucc 20850036, Int.ofNat 1899750, Int.ofNat 10694089, Int.negSucc 3957314,
    Int.negSucc 3454418, Int.ofNat 3218050, Int.negSucc 293014, Int.negSucc 978223, Int.ofNat 679579, Int.negSucc 139132, Int.negSucc 91824, Int.ofNat 97970,
    Int.negSucc 46675, Int.ofNat 12781, Int.negSucc 17, Int.negSucc 3617, Int.ofNat 2641, Int.negSucc 2046, Int.ofNat 772, Int.ofNat 567,
    Int.negSucc 441, Int.ofNat 717, Int.negSucc 1278, Int.ofNat 3446, Int.negSucc 4475, Int.negSucc 2488, Int.ofNat 16766, Int.negSucc 29075
],
  [
    Int.negSucc 72877554857339, Int.ofNat 56402466700512, Int.ofNat 79162846093356, Int.negSucc 84586969264662, Int.ofNat 73792657237, Int.ofNat 39004097549196, Int.negSucc 13519379600467, Int.negSucc 12274758797985,
    Int.ofNat 11273768414524, Int.negSucc 1082368102139, Int.negSucc 3314561319739, Int.ofNat 2372843857598, Int.negSucc 722999231733, Int.ofNat 139772164639, Int.negSucc 87123678843, Int.ofNat 30230247799,
    Int.ofNat 14256637896, Int.negSucc 5767916625, Int.negSucc 3272481369, Int.ofNat 690191216, Int.ofNat 472749258, Int.ofNat 16525440, Int.ofNat 28411141, Int.negSucc 7701777,
    Int.negSucc 57473889, Int.negSucc 17320471, Int.ofNat 33880513, Int.ofNat 15476817, Int.negSucc 19391659, Int.negSucc 6463907, Int.ofNat 11145283, Int.negSucc 212062,
    Int.negSucc 4829925, Int.ofNat 2218068, Int.ofNat 724354, Int.negSucc 1177440, Int.ofNat 461982, Int.ofNat 59262, Int.negSucc 163984, Int.ofNat 96494,
    Int.negSucc 27917, Int.negSucc 662, Int.ofNat 6336, Int.negSucc 4143, Int.ofNat 714, Int.ofNat 539, Int.negSucc 1952, Int.ofNat 2201,
    Int.negSucc 382, Int.negSucc 4257, Int.ofNat 9261, Int.negSucc 5336, Int.negSucc 7537, Int.ofNat 14933, Int.negSucc 4762, Int.negSucc 13208
],
  [
    Int.ofNat 60442630863042, Int.negSucc 48372740297154, Int.negSucc 57717422506563, Int.ofNat 56593351695762, Int.ofNat 5878075980962, Int.negSucc 21524340217296, Int.negSucc 5720199088714, Int.ofNat 17823968980751,
    Int.negSucc 7298495259443, Int.negSucc 2257927272948, Int.ofNat 3552724352119, Int.negSucc 2057013052073, Int.ofNat 851164787222, Int.negSucc 199284295071, Int.ofNat 5898402518, Int.negSucc 7540934722,
    Int.ofNat 6491372642, Int.ofNat 1816371585, Int.negSucc 946557300, Int.negSucc 309963840, Int.ofNat 69525801, Int.negSucc 16145742, Int.negSucc 21922996, Int.ofNat 27047326,
    Int.ofNat 26813474, Int.negSucc 8662637, Int.negSucc 19693945, Int.ofNat 2037043, Int.ofNat 11758041, Int.negSucc 1951698, Int.negSucc 5899475, Int.ofNat 2624652,
    Int.ofNat 1758717, Int.negSucc 1898165, Int.ofNat 272699, Int.ofNat 527826, Int.negSucc 404498, Int.ofNat 96437, Int.ofNat 46886, Int.negSucc 56100,
    Int.ofNat 27749, Int.negSucc 7989, Int.ofNat 428, Int.ofNat 1897, Int.negSucc 1379, Int.ofNat 949, Int.negSucc 313, Int.negSucc 400,
    Int.ofNat 259, Int.negSucc 430, Int.ofNat 704, Int.negSucc 1459, Int.ofNat 1715, Int.ofNat 1477, Int.negSucc 7517, Int.ofNat 12524
]
]

private def cd_LHA_l3d_c2_fst_p5 : List (List Int) := [
  [
    Int.ofNat 54094649490874, Int.negSucc 43150740915180, Int.negSucc 56216923383926, Int.ofNat 62233963763341, Int.negSucc 2883762900727, Int.negSucc 25550179175095, Int.ofNat 9219010213238, Int.ofNat 7637204541021,
    Int.negSucc 7002851427357, Int.ofNat 637103498314, Int.ofNat 2146569103896, Int.negSucc 1675642995158, Int.ofNat 607666503362, Int.negSucc 117802079088, Int.ofNat 39395706418, Int.negSucc 16873573727,
    Int.negSucc 5130106266, Int.ofNat 3227217800, Int.ofNat 1470609092, Int.negSucc 395286727, Int.negSucc 235371791, Int.negSucc 17924990, Int.negSucc 21784691, Int.ofNat 9961989,
    Int.ofNat 37784627, Int.ofNat 8122671, Int.negSucc 22944128, Int.negSucc 8394562, Int.ofNat 13211867, Int.ofNat 3323842, Int.negSucc 7444425, Int.ofNat 601359,
    Int.ofNat 3083503, Int.negSucc 1614658, Int.negSucc 365795, Int.ofNat 770321, Int.negSucc 337491, Int.negSucc 17433, Int.ofNat 103321, Int.negSucc 65621,
    Int.ofNat 20553, Int.negSucc 644, Int.negSucc 3566, Int.ofNat 2469, Int.negSucc 390, Int.negSucc 260, Int.ofNat 1008, Int.negSucc 1136,
    Int.ofNat 37, Int.ofNat 2432, Int.negSucc 5096, Int.ofNat 2782, Int.ofNat 4429, Int.negSucc 8207, Int.ofNat 2023, Int.ofNat 8429
],
  [
    Int.negSucc 30909579587856, Int.ofNat 25014243795852, Int.ofNat 28482004851409, Int.negSucc 27449821975463, Int.negSucc 3553070897729, Int.ofNat 9771999829770, Int.ofNat 4813343356144, Int.negSucc 10013129385723,
    Int.ofNat 3513657269543, Int.ofNat 1544869009606, Int.negSucc 1901002315016, Int.ofNat 1011250746706, Int.negSucc 438839320730, Int.ofNat 121001731735, Int.negSucc 3802403731, Int.negSucc 258428725,
    Int.negSucc 3158669384, Int.negSucc 239838431, Int.ofNat 476745436, Int.ofNat 77163125, Int.negSucc 35502170, Int.ofNat 13560720, Int.ofNat 8638480, Int.negSucc 14531817,
    Int.negSucc 11861178, Int.ofNat 5357725, Int.ofNat 9172317, Int.negSucc 1730066, Int.negSucc 5547119, Int.ofNat 1342895, Int.ofNat 2721337, Int.negSucc 1425185,
    Int.negSucc 740675, Int.ofNat 935632, Int.negSucc 179799, Int.negSucc 237555, Int.ofNat 200835, Int.negSucc 54098, Int.negSucc 19700, Int.ofNat 26826,
    Int.negSucc 13742, Int.ofNat 4130, Int.negSucc 414, Int.negSucc 805, Int.ofNat 587, Int.negSucc 363, Int.ofNat 117, Int.ofNat 193,
    Int.negSucc 103, Int.ofNat 234, Int.negSucc 393, Int.ofNat 534, Int.negSucc 428, Int.negSucc 836, Int.ofNat 2780, Int.negSucc 4214
],
  [
    Int.negSucc 36311978948808, Int.ofNat 29376819245831, Int.ofNat 36714679856514, Int.negSucc 41039602051705, Int.ofNat 2433329666634, Int.ofNat 15771902737977, Int.negSucc 5236017162949, Int.negSucc 5062503366415,
    Int.ofNat 4246201420460, Int.negSucc 247111905201, Int.negSucc 1391891371886, Int.ofNat 1106725890873, Int.negSucc 438293527172, Int.ofNat 86261190565, Int.negSucc 16644111037, Int.ofNat 9119125114,
    Int.ofNat 1147447238, Int.negSucc 1762514893, Int.negSucc 563848980, Int.ofNat 223657474, Int.ofNat 106058787, Int.ofNat 13554904, Int.ofNat 14785100, Int.negSucc 8750258,
    Int.negSucc 23145122, Int.negSucc 3155256, Int.ofNat 14446513, Int.ofNat 4143381, Int.negSucc 8364533, Int.negSucc 1510459, Int.ofNat 4629007, Int.negSucc 632357,
    Int.negSucc 1836398, Int.ofNat 1078719, Int.ofNat 160568, Int.negSucc 469551, Int.ofNat 226184, Int.negSucc 1939, Int.negSucc 60457, Int.ofNat 41389,
    Int.negSucc 13969, Int.ofNat 1124, Int.ofNat 1834, Int.negSucc 1428, Int.ofNat 262, Int.ofNat 71, Int.negSucc 470, Int.ofNat 564,
    Int.ofNat 42, Int.negSucc 1258, Int.ofNat 2564, Int.negSucc 1280, Int.negSucc 2463, Int.ofNat 4109, Int.negSucc 411, Int.negSucc 5404
],
  [
    Int.ofNat 15353073837189, Int.negSucc 12602966983450, Int.negSucc 13597974761680, Int.ofNat 13000943613784, Int.ofNat 1845076557173, Int.negSucc 4182193653853, Int.negSucc 3199330984253, Int.ofNat 5266675356839,
    Int.negSucc 1588772217172, Int.negSucc 934989053021, Int.ofNat 962836214467, Int.negSucc 480618035534, Int.ofNat 222518820207, Int.negSucc 68736392411, Int.ofNat 1098215892, Int.ofNat 2115920043,
    Int.ofNat 1735328516, Int.negSucc 219690130, Int.negSucc 274094667, Int.ofNat 1476982, Int.ofNat 22441445, Int.negSucc 9261899, Int.negSucc 3237045, Int.ofNat 7685382,
    Int.ofNat 4905130, Int.negSucc 3244698, Int.negSucc 4081676, Int.ofNat 1275784, Int.ofNat 2507506, Int.negSucc 872167, Int.negSucc 1191752, Int.ofNat 760345,
    Int.ofNat 280072, Int.negSucc 448172, Int.ofNat 113244, Int.ofNat 99998, Int.negSucc 96892, Int.ofNat 29932, Int.ofNat 7232, Int.negSucc 12283,
    Int.ofNat 6618, Int.negSucc 2110, Int.ofNat 334, Int.ofNat 303, Int.negSucc 233, Int.ofNat 132, Int.negSucc 58, Int.negSucc 69,
    Int.ofNat 27, Int.negSucc 151, Int.ofNat 281, Int.negSucc 222, Int.negSucc 26, Int.ofNat 565, Int.negSucc 982, Int.ofNat 1092
],
  [
    Int.ofNat 24569084590621, Int.negSucc 19977486385190, Int.negSucc 24486272778057, Int.ofNat 27306886798698, Int.negSucc 1565786705272, Int.negSucc 10185091062220, Int.ofNat 2962734850903, Int.ofNat 3611560386099,
    Int.negSucc 2751335982615, Int.ofNat 59533542380, Int.ofNat 955206035488, Int.negSucc 749563041629, Int.ofNat 308188186060, Int.negSucc 61370116300, Int.ofNat 7883009069, Int.negSucc 5435373225,
    Int.ofNat 93129800, Int.ofNat 1063452319, Int.ofNat 213671324, Int.negSucc 139484269, Int.negSucc 50834308, Int.negSucc 9347288, Int.negSucc 10041323, Int.ofNat 6801345,
    Int.ofNat 14777161, Int.ofNat 1156866, Int.negSucc 9413074, Int.negSucc 2172657, Int.ofNat 5471642, Int.ofNat 713904, Int.negSucc 2988520, Int.ofNat 529871,
    Int.ofNat 1147270, Int.negSucc 731570, Int.negSucc 71990, Int.ofNat 298559, Int.negSucc 153728, Int.ofNat 7387, Int.ofNat 37136, Int.negSucc 26967,
    Int.ofNat 9618, Int.negSucc 1106, Int.negSucc 1000, Int.ofNat 892, Int.negSucc 203, Int.ofNat 9, Int.ofNat 231, Int.negSucc 312,
    Int.negSucc 40, Int.ofNat 682, Int.negSucc 1368, Int.ofNat 605, Int.ofNat 1472, Int.negSucc 2178, Int.negSucc 214, Int.ofNat 3714
],
  [
    Int.negSucc 10598774062288, Int.ofNat 8772874382824, Int.ofNat 9335316791771, Int.negSucc 9188390821192, Int.negSucc 940417183467, Int.ofNat 2828498551833, Int.ofNat 1952919750700, Int.negSucc 3380833278654,
    Int.ofNat 1031001338575, Int.ofNat 600429026896, Int.negSucc 625284162173, Int.ofNat 321520417566, Int.negSucc 153354138107, Int.ofNat 47353924284, Int.negSucc 393570167, Int.negSucc 1644476995,
    Int.negSucc 1183935806, Int.ofNat 191071652, Int.ofNat 177336964, Int.negSucc 7145863, Int.negSucc 13620126, Int.ofNat 6983224, Int.ofNat 2223379, Int.negSucc 5178768,
    Int.negSucc 3423008, Int.ofNat 2104718, Int.ofNat 2808141, Int.negSucc 799709, Int.negSucc 1722292, Int.ofNat 558920, Int.ofNat 825104, Int.negSucc 505328,
    Int.negSucc 200770, Int.ofNat 304190, Int.negSucc 72664, Int.negSucc 70220, Int.ofNat 65735, Int.negSucc 19506, Int.negSucc 5482, Int.ofNat 8501,
    Int.negSucc 4431, Int.ofNat 1347, Int.negSucc 193, Int.negSucc 192, Int.ofNat 127, Int.negSucc 64, Int.ofNat 27, Int.ofNat 42,
    Int.negSucc 0, Int.ofNat 68, Int.negSucc 137, Int.ofNat 99, Int.ofNat 20, Int.negSucc 291, Int.ofNat 485, Int.negSucc 524
],
  [
    Int.negSucc 16165097877312, Int.ofNat 13136484149489, Int.ofNat 16143563741831, Int.negSucc 18023029791291, Int.ofNat 1064432893179, Int.ofNat 6732800245817, Int.negSucc 2021315228745, Int.negSucc 2329425534434,
    Int.ofNat 1810823307554, Int.negSucc 55521565930, Int.negSucc 623441707499, Int.ofNat 496254578780, Int.negSucc 203969145577, Int.ofNat 39310897006, Int.negSucc 4696666316, Int.ofNat 3793375473,
    Int.negSucc 183261664, Int.negSucc 735221436, Int.negSucc 118918845, Int.ofNat 96383562, Int.ofNat 30813474, Int.ofNat 5775681, Int.ofNat 6806181, Int.negSucc 4532085,
    Int.negSucc 9751465, Int.negSucc 709009, Int.ofNat 6215583, Int.ofNat 1402615, Int.negSucc 3611494, Int.negSucc 457270, Int.ofNat 1970551, Int.negSucc 355061,
    Int.negSucc 754888, Int.ofNat 484157, Int.ofNat 45838, Int.negSucc 196477, Int.ofNat 101677, Int.negSucc 5255, Int.negSucc 24285, Int.ofNat 17753,
    Int.negSucc 6382, Int.ofNat 767, Int.ofNat 642, Int.negSucc 589, Int.ofNat 145, Int.negSucc 22, Int.negSucc 138, Int.ofNat 197,
    Int.ofNat 25, Int.negSucc 429, Int.ofNat 857, Int.negSucc 350, Int.negSucc 977, Int.ofNat 1364, Int.ofNat 282, Int.negSucc 2614
],
  [
    Int.ofNat 11163188012016, Int.negSucc 9198898988448, Int.negSucc 10246242667081, Int.ofNat 10606331797726, Int.ofNat 374891087942, Int.negSucc 3504584276919, Int.negSucc 900533107381, Int.ofNat 2886022888932,
    Int.negSucc 1126343873799, Int.negSucc 408355087043, Int.ofNat 578025575702, Int.negSucc 338386472252, Int.ofNat 155015119791, Int.negSucc 42489960429, Int.ofNat 1195156281, Int.ofNat 353853805,
    Int.ofNat 900594026, Int.ofNat 21559010, Int.negSucc 101231900, Int.negSucc 15486086, Int.ofNat 2930555, Int.negSucc 6348410, Int.negSucc 3114070, Int.ofNat 4696052,
    Int.ofNat 4613215, Int.negSucc 1334464, Int.negSucc 3384070, Int.ofNat 252766, Int.ofNat 2030553, Int.negSucc 293633, Int.negSucc 1026806, Int.ofNat 437795,
    Int.ofNat 311659, Int.negSucc 324196, Int.ofNat 41181, Int.ofNat 93869, Int.negSucc 69395, Int.ofNat 14980, Int.ofNat 9355, Int.negSucc 10013,
    Int.ofNat 4564, Int.negSucc 1119, Int.negSucc 7, Int.ofNat 264, Int.negSucc 118, Int.ofNat 48, Int.ofNat 11, Int.negSucc 71,
    Int.negSucc 9, Int.ofNat 49, Int.negSucc 96, Int.ofNat 10, Int.ofNat 201, Int.negSucc 101, Int.negSucc 390, Int.ofNat 928
]
]

private def cd_LHA_l3d_c2_fst_p6 : List (List Int) := [
  [
    Int.ofNat 7859390231507, Int.negSucc 6346872295816, Int.negSucc 8095836967709, Int.ofNat 9241364919995, Int.negSucc 791160996428, Int.negSucc 3584998513736, Int.ofNat 1581130531367, Int.ofNat 807182229508,
    Int.negSucc 918234179067, Int.ofNat 144039076286, Int.ofNat 266329059575, Int.negSucc 243572208820, Int.ofNat 95591544641, Int.negSucc 14920777624, Int.ofNat 2790254564, Int.negSucc 2673041447,
    Int.negSucc 99245346, Int.ofNat 493652929, Int.ofNat 102723910, Int.negSucc 61427860, Int.negSucc 20917307, Int.negSucc 2091788, Int.negSucc 3755459, Int.ofNat 1805391,
    Int.ofNat 5303700, Int.ofNat 811077, Int.negSucc 3266050, Int.negSucc 995943, Int.ofNat 1880722, Int.ofNat 378914, Int.negSucc 1046886, Int.ofNat 123897,
    Int.ofNat 421994, Int.negSucc 238827, Int.negSucc 40970, Int.ofNat 106516, Int.negSucc 49806, Int.negSucc 314, Int.ofNat 13715, Int.negSucc 9226,
    Int.ofNat 3078, Int.negSucc 230, Int.negSucc 423, Int.ofNat 326, Int.negSucc 69, Int.ofNat 6, Int.ofNat 86, Int.negSucc 112,
    Int.negSucc 13, Int.ofNat 268, Int.negSucc 538, Int.ofNat 221, Int.ofNat 602, Int.negSucc 869, Int.negSucc 117, Int.ofNat 1542
],
  [
    Int.negSucc 11983957942365, Int.ofNat 9808552129896, Int.ofNat 11433958161250, Int.negSucc 12245137765674, Int.ofNat 97870014336, Int.ofNat 4313803364042, Int.negSucc 106171935192, Int.negSucc 2511824341696,
    Int.ofNat 1274405097881, Int.ofNat 229465359470, Int.negSucc 553654787191, Int.ofNat 365966933642, Int.negSucc 159540742477, Int.ofNat 38355243985, Int.negSucc 2339393084, Int.ofNat 1043688485,
    Int.negSucc 586291469, Int.negSucc 256714828, Int.ofNat 19906874, Int.ofNat 41260290, Int.ofNat 8528560, Int.ofNat 5663991, Int.ofNat 4087612, Int.negSucc 4296219,
    Int.negSucc 5963954, Int.ofNat 565008, Int.ofNat 4067431, Int.ofNat 309699, Int.negSucc 2401914, Int.ofNat 25627, Int.ofNat 1261926, Int.negSucc 378762,
    Int.negSucc 434475, Int.ofNat 353112, Int.negSucc 9624, Int.negSucc 120718, Int.ofNat 74946, Int.negSucc 10704, Int.negSucc 13569, Int.ofNat 11824,
    Int.negSucc 4832, Int.ofNat 925, Int.ofNat 215, Int.negSucc 353, Int.ofNat 120, Int.negSucc 37, Int.negSucc 52, Int.ofNat 109,
    Int.ofNat 12, Int.negSucc 170, Int.ofNat 339, Int.negSucc 121, Int.negSucc 442, Int.ofNat 509, Int.ofNat 329, Int.negSucc 1423
],
  [
    Int.ofNat 2192551744535, Int.negSucc 1844088012959, Int.negSucc 1736783823478, Int.ofNat 1512487282436, Int.ofNat 425031941098, Int.negSucc 340757073851, Int.negSucc 889129749975, Int.ofNat 968625127517,
    Int.negSucc 186296752935, Int.negSucc 219174899852, Int.ofNat 160174548519, Int.negSucc 64761826495, Int.ofNat 34382880473, Int.negSucc 13194490628, Int.negSucc 241818935, Int.ofNat 1004809797,
    Int.ofNat 377990953, Int.negSucc 148369550, Int.negSucc 69620803, Int.ofNat 13140211, Int.ofNat 7210183, Int.negSucc 2024160, Int.negSucc 88843, Int.ofNat 1380003,
    Int.ofNat 264543, Int.negSucc 798247, Int.negSucc 388338, Int.ofNat 410314, Int.ofNat 257934, Int.negSucc 237966, Int.negSucc 100831, Int.ofNat 142548,
    Int.negSucc 1632, Int.negSucc 60121, Int.ofNat 29638, Int.ofNat 5904, Int.negSucc 13291, Int.ofNat 6271, Int.negSucc 355, Int.negSucc 1292,
    Int.ofNat 934, Int.negSucc 389, Int.ofNat 126, Int.ofNat 9, Int.negSucc 26, Int.ofNat 16, Int.negSucc 19, Int.ofNat 2,
    Int.ofNat 1, Int.negSucc 60, Int.ofNat 120, Int.negSucc 56, Int.negSucc 104, Int.ofNat 217, Int.negSucc 106, Int.negSucc 113
],
  [
    Int.ofNat 6119824800063, Int.negSucc 4976058444651, Int.negSucc 6065060095424, Int.ofNat 6709869181784, Int.negSucc 323084504872, Int.negSucc 2489072495366, Int.ofNat 624413610429, Int.ofNat 966373249459,
    Int.negSucc 682324092345, Int.negSucc 6042914901, Int.ofNat 246351310721, Int.negSucc 188295657401, Int.ofNat 78058693332, Int.negSucc 15716336992, Int.ofNat 1670509175, Int.negSucc 1286190720,
    Int.ofNat 116829939, Int.ofNat 254358362, Int.ofNat 33498774, Int.negSucc 34105684, Int.negSucc 10133362, Int.negSucc 2274985, Int.negSucc 2494164, Int.ofNat 1812075,
    Int.ofNat 3571861, Int.ofNat 157357, Int.negSucc 2303479, Int.negSucc 457400, Int.ofNat 1342141, Int.ofNat 136260, Int.negSucc 727322, Int.ofNat 146470,
    Int.ofNat 273647, Int.negSucc 183096, Int.negSucc 12927, Int.ofNat 71979, Int.negSucc 38527, Int.ofNat 2700, Int.ofNat 8747, Int.negSucc 6594,
    Int.ofNat 2434, Int.negSucc 330, Int.negSucc 216, Int.ofNat 216, Int.negSucc 58, Int.ofNat 12, Int.ofNat 46, Int.negSucc 71,
    Int.negSucc 8, Int.ofNat 146, Int.negSucc 292, Int.ofNat 115, Int.ofNat 344, Int.negSucc 461, Int.negSucc 132, Int.ofNat 958
],
  [
    Int.negSucc 6475593750166, Int.ofNat 5298649475858, Int.ofNat 6162344807598, Int.negSucc 6564987510381, Int.ofNat 8008610942, Int.ofNat 2312351412296, Int.ofNat 6784516093, Int.negSucc 1401941031941,
    Int.ofNat 691187520044, Int.ofNat 136666422808, Int.negSucc 304911414284, Int.ofNat 197709798541, Int.negSucc 86160493047, Int.ofNat 21173621905, Int.negSucc 1366473343, Int.ofNat 488378386,
    Int.negSucc 301928600, Int.negSucc 126980199, Int.ofNat 9370369, Int.ofNat 21004397, Int.ofNat 4721895, Int.ofNat 3134716, Int.ofNat 2144525, Int.negSucc 2339035,
    Int.negSucc 3184842, Int.ofNat 328047, Int.ofNat 2181207, Int.ofNat 151012, Int.negSucc 1289629, Int.ofNat 22391, Int.ofNat 676222, Int.negSucc 207218,
    Int.negSucc 231389, Int.ofNat 190401, Int.negSucc 6236, Int.negSucc 64569, Int.ofNat 40447, Int.negSucc 5931, Int.negSucc 7230, Int.ofNat 6355,
    Int.negSucc 2610, Int.ofNat 506, Int.ofNat 111, Int.negSucc 189, Int.ofNat 64, Int.negSucc 18, Int.negSucc 29, Int.ofNat 60,
    Int.ofNat 5, Int.negSucc 90, Int.ofNat 182, Int.negSucc 69, Int.negSucc 230, Int.ofNat 272, Int.ofNat 163, Int.negSucc 735
],
  [
    Int.ofNat 2601434722498, Int.negSucc 2140907452836, Int.negSucc 2370123725185, Int.ofNat 2408875216281, Int.ofNat 144458093489, Int.negSucc 796646537442, Int.negSucc 287624985923, Int.ofNat 728350265237,
    Int.negSucc 266706987321, Int.negSucc 110533769014, Int.ofNat 141970094114, Int.negSucc 78856106419, Int.ofNat 35999661369, Int.negSucc 10441675385, Int.ofNat 426852676, Int.ofNat 171128540,
    Int.ofNat 186528915, Int.negSucc 8599628, Int.negSucc 20979650, Int.negSucc 2106975, Int.ofNat 433291, Int.negSucc 1567253, Int.negSucc 645775, Int.ofNat 1111831,
    Int.ofNat 1032918, Int.negSucc 334398, Int.negSucc 770047, Int.ofNat 76043, Int.ofNat 464058, Int.negSucc 77520, Int.negSucc 233050, Int.ofNat 104719,
    Int.ofNat 68930, Int.negSucc 75066, Int.ofNat 10704, Int.ofNat 21155, Int.negSucc 16112, Int.ofNat 3645, Int.ofNat 2071, Int.negSucc 2296,
    Int.ofNat 1063, Int.negSucc 268, Int.ofNat 3, Int.ofNat 60, Int.negSucc 27, Int.ofNat 9, Int.ofNat 4, Int.negSucc 18,
    Int.negSucc 0, Int.ofNat 10, Int.negSucc 22, Int.ofNat 8, Int.ofNat 37, Int.negSucc 22, Int.negSucc 70, Int.ofNat 175
],
  [
    Int.ofNat 628618822224, Int.negSucc 504916323467, Int.negSucc 680600131697, Int.ofNat 816481095116, Int.negSucc 117005535867, Int.negSucc 327850801412, Int.ofNat 222755890636, Int.ofNat 6376024019,
    Int.negSucc 75542737544, Int.ofNat 30342631292, Int.ofNat 14279545409, Int.negSucc 19610262085, Int.ofNat 7275209613, Int.negSucc 542290160, Int.ofNat 228631003, Int.negSucc 334107370,
    Int.negSucc 22077488, Int.ofNat 58832924, Int.ofNat 12643616, Int.negSucc 6972305, Int.negSucc 2292755, Int.negSucc 65299, Int.negSucc 376600, Int.ofNat 91869,
    Int.ofNat 502186, Int.ofNat 127184, Int.negSucc 294820, Int.negSucc 121922, Int.ofNat 167442, Int.ofNat 51594, Int.negSucc 95865, Int.ofNat 3248,
    Int.ofNat 41287, Int.negSucc 19580, Int.negSucc 5828, Int.ofNat 10015, Int.negSucc 4029, Int.negSucc 416, Int.ofNat 1355, Int.negSucc 817,
    Int.ofNat 241, Int.ofNat 1, Int.negSucc 48, Int.ofNat 30, Int.negSucc 5, Int.ofNat 0, Int.ofNat 8, Int.negSucc 10,
    Int.negSucc 1, Int.ofNat 29, Int.negSucc 57, Int.ofNat 22, Int.ofNat 65, Int.negSucc 94, Int.negSucc 11, Int.ofNat 164
],
  [
    Int.negSucc 1704258218565, Int.ofNat 1390670839577, Int.ofNat 1651208964442, Int.negSucc 1789319010220, Int.ofNat 40395936077, Int.ofNat 645690003947, Int.negSucc 74984820619, Int.negSucc 325472638352,
    Int.ofNat 185533543790, Int.ofNat 21010211828, Int.negSucc 75176644577, Int.ofNat 52181106231, Int.negSucc 22245920834, Int.ofNat 5055941688, Int.negSucc 412615848, Int.ofNat 227716826,
    Int.negSucc 57193914, Int.negSucc 49582760, Int.negSucc 3015598, Int.ofNat 7233958, Int.ofNat 1973215, Int.ofNat 744392, Int.ofNat 619630, Int.negSucc 565823,
    Int.negSucc 907138, Int.ofNat 28132, Int.ofNat 603652, Int.ofNat 78837, Int.negSucc 354489, Int.negSucc 13649, Int.ofNat 188801, Int.negSucc 48380,
    Int.negSucc 67672, Int.ofNat 50468, Int.ofNat 695, Int.negSucc 18343, Int.ofNat 10676, Int.negSucc 1198, Int.negSucc 2140, Int.ofNat 1745,
    Int.negSucc 682, Int.ofNat 114, Int.ofNat 43, Int.negSucc 54, Int.ofNat 16, Int.negSucc 4, Int.negSucc 10, Int.ofNat 17,
    Int.ofNat 1, Int.negSucc 31, Int.ofNat 63, Int.negSucc 24, Int.negSucc 76, Int.ofNat 97, Int.ofNat 38, Int.negSucc 224
]
]

def cd_LHA_l3d_c2_fst_M : List (List Int) := cd_LHA_l3d_c2_fst_p0 ++ cd_LHA_l3d_c2_fst_p1 ++ cd_LHA_l3d_c2_fst_p2 ++ cd_LHA_l3d_c2_fst_p3 ++ cd_LHA_l3d_c2_fst_p4 ++ cd_LHA_l3d_c2_fst_p5 ++ cd_LHA_l3d_c2_fst_p6
def cd_LHA_l3d_c2_fst : List (List Int) × Nat := (cd_LHA_l3d_c2_fst_M, 15726923725517)

private def cd_LHA_l3d_c2_snd_p0 : List (List Int) := [
  [
    Int.ofNat 865324426, Int.negSucc 2925174621, Int.ofNat 1595605405, Int.negSucc 2750775548, Int.ofNat 1182628276, Int.negSucc 2302577063, Int.ofNat 505990002, Int.negSucc 1433838752,
    Int.negSucc 304287453, Int.negSucc 90246548, Int.negSucc 939467390, Int.ofNat 1442556492, Int.negSucc 1049509893, Int.ofNat 2339124758, Int.negSucc 646676229, Int.ofNat 1600788493,
    Int.negSucc 297363544, Int.negSucc 519276547, Int.negSucc 298160157, Int.negSucc 1445572419, Int.ofNat 155029839, Int.ofNat 415808416, Int.ofNat 867785391, Int.ofNat 686029541,
    Int.negSucc 195190588, Int.negSucc 1695971448, Int.negSucc 357678165, Int.ofNat 1999940843, Int.ofNat 3110617, Int.negSucc 1316423304, Int.ofNat 275075080, Int.ofNat 524630197,
    Int.negSucc 214181782, Int.negSucc 127904071, Int.ofNat 87457370, Int.ofNat 15630657, Int.negSucc 23080904, Int.ofNat 1072341, Int.ofNat 4151567, Int.negSucc 928278,
    Int.negSucc 491190, Int.ofNat 219515, Int.ofNat 28447, Int.negSucc 31975, Int.ofNat 2010, Int.ofNat 3093, Int.negSucc 699, Int.negSucc 176,
    Int.ofNat 88, Int.ofNat 0, Int.negSucc 6, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1249212461, Int.ofNat 4256735655, Int.negSucc 2320831949, Int.ofNat 4020394505, Int.negSucc 1774776978, Int.ofNat 3398494407, Int.negSucc 871277486, Int.ofNat 2167624225,
    Int.ofNat 228277744, Int.ofNat 235197057, Int.ofNat 1126226685, Int.negSucc 1993719370, Int.ofNat 1366533965, Int.negSucc 3319317057, Int.ofNat 953295043, Int.negSucc 2286903728,
    Int.ofNat 567249807, Int.ofNat 732519897, Int.ofNat 482617779, Int.ofNat 2026099718, Int.negSucc 322567844, Int.negSucc 634882658, Int.negSucc 1226357410, Int.negSucc 949501599,
    Int.ofNat 398531620, Int.ofNat 2439032175, Int.ofNat 313562632, Int.negSucc 2848267620, Int.ofNat 150049975, Int.ofNat 1843365792, Int.negSucc 463652935, Int.negSucc 718883891,
    Int.ofNat 325702360, Int.ofNat 169008080, Int.negSucc 127860778, Int.negSucc 18323903, Int.ofNat 32896564, Int.negSucc 2338001, Int.negSucc 5774896, Int.ofNat 1436317,
    Int.ofNat 658773, Int.negSucc 322298, Int.negSucc 33529, Int.ofNat 45607, Int.negSucc 3670, Int.negSucc 4286, Int.ofNat 1057, Int.ofNat 230,
    Int.negSucc 128, Int.ofNat 1, Int.ofNat 9, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 288683194, Int.negSucc 1064070019, Int.ofNat 575018724, Int.negSucc 1044531720, Int.ofNat 560609914, Int.negSucc 957925125, Int.ofNat 515470469, Int.negSucc 726066855,
    Int.ofNat 418492232, Int.negSucc 294640732, Int.ofNat 254583188, Int.ofNat 260271229, Int.ofNat 18500245, Int.ofNat 642417710, Int.negSucc 262400472, Int.ofNat 481801233,
    Int.negSucc 441263023, Int.negSucc 129146579, Int.negSucc 233148272, Int.negSucc 338554514, Int.ofNat 296249563, Int.ofNat 222929078, Int.ofNat 230622766, Int.ofNat 134569793,
    Int.negSucc 359351494, Int.negSucc 549818391, Int.ofNat 384273145, Int.ofNat 576208413, Int.negSucc 381798970, Int.negSucc 300910471, Int.ofNat 256734540, Int.ofNat 80963830,
    Int.negSucc 112511785, Int.negSucc 4313059, Int.ofNat 33248566, Int.negSucc 5210517, Int.negSucc 6682065, Int.ofNat 2302905, Int.ofNat 851049, Int.negSucc 547103,
    Int.negSucc 40373, Int.ofNat 86629, Int.negSucc 9041, Int.negSucc 9316, Int.ofNat 2560, Int.ofNat 593, Int.negSucc 351, Int.negSucc 0,
    Int.ofNat 30, Int.negSucc 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 187903112, Int.negSucc 589445392, Int.ofNat 311394779, Int.negSucc 518554723, Int.ofNat 120567150, Int.negSucc 365569184, Int.negSucc 173671232, Int.negSucc 120561459,
    Int.negSucc 489232841, Int.ofNat 198963932, Int.negSucc 662206813, Int.ofNat 510175363, Int.negSucc 519830369, Int.ofNat 639235229, Int.negSucc 97192665, Int.ofNat 391730057,
    Int.ofNat 206912802, Int.negSucc 166181460, Int.ofNat 31565520, Int.negSucc 434938915, Int.negSucc 160881152, Int.ofNat 42625239, Int.ofNat 246544234, Int.ofNat 217654563,
    Int.ofNat 184609593, Int.negSucc 394141691, Int.negSucc 475398175, Int.ofNat 526104218, Int.ofNat 301307815, Int.negSucc 408985586, Int.negSucc 67332005, Int.ofNat 194153154,
    Int.negSucc 16372459, Int.negSucc 59711247, Int.ofNat 16738588, Int.ofNat 11905437, Int.negSucc 6090315, Int.negSucc 1319155, Int.ofNat 1379021, Int.negSucc 19865,
    Int.negSucc 212361, Int.ofNat 39167, Int.ofNat 21628, Int.negSucc 8392, Int.negSucc 1097, Int.ofNat 1065, Int.negSucc 61, Int.negSucc 88,
    Int.ofNat 18, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 310546023, Int.negSucc 992358716, Int.ofNat 564398926, Int.negSucc 926036360, Int.ofNat 392112144, Int.negSucc 762576401, Int.ofNat 112937441, Int.negSucc 457358724,
    Int.negSucc 215187366, Int.ofNat 3860124, Int.negSucc 458252422, Int.ofNat 526686241, Int.negSucc 462047919, Int.ofNat 839340279, Int.negSucc 228617155, Int.ofNat 595660232,
    Int.negSucc 28110518, Int.negSucc 158927620, Int.negSucc 66221016, Int.negSucc 552130241, Int.negSucc 315196, Int.ofNat 91000247, Int.ofNat 316319978, Int.ofNat 292858318,
    Int.ofNat 625297, Int.negSucc 601376962, Int.negSucc 246216391, Int.ofNat 712522745, Int.ofNat 95712573, Int.negSucc 485359781, Int.ofNat 53545874, Int.ofNat 202091598,
    Int.negSucc 63126612, Int.negSucc 52720667, Int.ofNat 28801379, Int.ofNat 7733956, Int.negSucc 8074633, Int.negSucc 72381, Int.ofNat 1526836, Int.negSucc 263813,
    Int.negSucc 192738, Int.ofNat 71735, Int.ofNat 13377, Int.negSucc 11122, Int.ofNat 324, Int.ofNat 1132, Int.negSucc 216, Int.negSucc 70,
    Int.ofNat 30, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1026845646, Int.ofNat 3438754139, Int.negSucc 1874676545, Int.ofNat 3219423109, Int.negSucc 1330486179, Int.ofNat 2668595205, Int.negSucc 448669841, Int.ofNat 1622477029,
    Int.ofNat 587480348, Int.ofNat 25862479, Int.ofNat 1359149437, Int.negSucc 1784219007, Int.ofNat 1398790904, Int.negSucc 2841923797, Int.ofNat 740589822, Int.negSucc 1958205397,
    Int.ofNat 209686820, Int.ofNat 612535236, Int.ofNat 313177476, Int.ofNat 1807007493, Int.negSucc 80224239, Int.negSucc 435705788, Int.negSucc 1080574575, Int.negSucc 894998399,
    Int.ofNat 128697467, Int.ofNat 2047014617, Int.ofNat 632446449, Int.negSucc 2425661310, Int.negSucc 167974347, Int.ofNat 1627060754, Int.negSucc 254416333, Int.negSucc 665000752,
    Int.ofNat 235924815, Int.ofNat 168912596, Int.negSucc 101849885, Int.negSucc 23207889, Int.ofNat 27787921, Int.negSucc 394474, Int.negSucc 5150459, Int.ofNat 991204,
    Int.ofNat 635605, Int.negSucc 253367, Int.negSucc 41787, Int.ofNat 38342, Int.negSucc 1547, Int.negSucc 3839, Int.ofNat 773, Int.ofNat 232,
    Int.negSucc 104, Int.negSucc 2, Int.ofNat 8, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 693633556, Int.negSucc 2573288429, Int.ofNat 1328413003, Int.negSucc 2482587034, Int.ofNat 1141123681, Int.negSucc 2197737857, Int.ofNat 813183566, Int.negSucc 1553189686,
    Int.ofNat 379329713, Int.negSucc 447529215, Int.negSucc 49020689, Int.ofNat 913283043, Int.negSucc 350317366, Int.ofNat 1803308172, Int.negSucc 538262040, Int.ofNat 1303560010,
    Int.negSucc 689587184, Int.negSucc 389090727, Int.negSucc 489305259, Int.negSucc 1065524207, Int.ofNat 441916867, Int.ofNat 477808504, Int.ofNat 721639691, Int.ofNat 487477716,
    Int.negSucc 615225202, Int.negSucc 1453204649, Int.ofNat 391873309, Int.ofNat 1596465377, Int.negSucc 507575885, Int.negSucc 944458683, Int.ofNat 448206262, Int.ofNat 326591562,
    Int.negSucc 233988757, Int.negSucc 60539742, Int.ofNat 79135782, Int.ofNat 408916, Int.negSucc 18244691, Int.ofNat 3255369, Int.ofNat 2851805, Int.negSucc 1062466,
    Int.negSucc 265563, Int.ofNat 199441, Int.ofNat 2085, Int.negSucc 25086, Int.ofNat 3860, Int.ofNat 2063, Int.negSucc 714, Int.negSucc 79,
    Int.ofNat 74, Int.negSucc 5, Int.negSucc 4, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 890857695, Int.negSucc 2485583965, Int.ofNat 1499964700, Int.negSucc 2172388430, Int.ofNat 660596414, Int.negSucc 1504613125, Int.negSucc 649566513, Int.negSucc 453219626,
    Int.negSucc 2090140331, Int.ofNat 892209722, Int.negSucc 2949145051, Int.ofNat 2180296403, Int.negSucc 2426143679, Int.ofNat 2709581610, Int.negSucc 568381846, Int.ofNat 1700452759,
    Int.ofNat 935109870, Int.negSucc 618832634, Int.ofNat 303909280, Int.negSucc 1855141955, Int.negSucc 719658100, Int.ofNat 41962550, Int.ofNat 934471415, Int.ofNat 966173415,
    Int.ofNat 982335573, Int.negSucc 1611978553, Int.negSucc 2220056008, Int.ofNat 2188963598, Int.ofNat 1405113490, Int.negSucc 1728909011, Int.negSucc 336666111, Int.ofNat 827629107,
    Int.negSucc 55458888, Int.negSucc 255652342, Int.ofNat 68243462, Int.ofNat 51113003, Int.negSucc 25405255, Int.negSucc 5688214, Int.ofNat 5785599, Int.negSucc 75612,
    Int.negSucc 889769, Int.ofNat 165308, Int.ofNat 89789, Int.negSucc 35375, Int.negSucc 4370, Int.ofNat 4460, Int.negSucc 288, Int.negSucc 364,
    Int.ofNat 82, Int.ofNat 16, Int.negSucc 8, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def cd_LHA_l3d_c2_snd_p1 : List (List Int) := [
  [
    Int.negSucc 2217157624, Int.ofNat 7036993216, Int.negSucc 3961186279, Int.ofNat 6467543870, Int.negSucc 2534192955, Int.ofNat 5127804630, Int.negSucc 254301222, Int.ofNat 2750930272,
    Int.ofNat 2361347225, Int.negSucc 668726191, Int.ofNat 4171096137, Int.negSucc 4339048294, Int.ofNat 3887094291, Int.negSucc 6268035550, Int.ofNat 1571503699, Int.negSucc 4126616928,
    Int.negSucc 342918902, Int.ofNat 1429204513, Int.ofNat 215838639, Int.ofNat 4014470507, Int.ofNat 384788270, Int.negSucc 746049937, Int.negSucc 2249689833, Int.negSucc 1959811154,
    Int.negSucc 562324491, Int.ofNat 4215767744, Int.ofNat 2565461703, Int.negSucc 5241507204, Int.negSucc 1251560617, Int.ofNat 3708289033, Int.negSucc 156987044, Int.negSucc 1601193934,
    Int.ofNat 403845351, Int.ofNat 438189944, Int.negSucc 205352267, Int.negSucc 71162593, Int.ofNat 60762808, Int.ofNat 3262476, Int.negSucc 12011080, Int.ofNat 1605594,
    Int.ofNat 1603869, Int.negSucc 510522, Int.negSucc 126967, Int.ofNat 84421, Int.ofNat 570, Int.negSucc 9094, Int.ofNat 1412, Int.ofNat 617,
    Int.negSucc 220, Int.negSucc 15, Int.ofNat 19, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1740031662, Int.negSucc 5850051821, Int.ofNat 3225009319, Int.negSucc 5506567259, Int.ofNat 2441650678, Int.negSucc 4618111456, Int.ofNat 1147655311, Int.negSucc 2887926416,
    Int.negSucc 423608419, Int.negSucc 208431725, Int.negSucc 1697877936, Int.ofNat 2840201529, Int.negSucc 2008379469, Int.ofNat 4602967531, Int.negSucc 1341878367, Int.ofNat 3117366428,
    Int.negSucc 695682078, Int.negSucc 1044708394, Int.negSucc 584707860, Int.negSucc 2782435525, Int.ofNat 385589389, Int.ofNat 872621826, Int.ofNat 1647990561, Int.ofNat 1272691342,
    Int.negSucc 418971895, Int.negSucc 3318474224, Int.negSucc 585384844, Int.ofNat 3925612571, Int.negSucc 105792018, Int.negSucc 2565913144, Int.ofNat 599270817, Int.ofNat 1010393521,
    Int.negSucc 439966782, Int.negSucc 240934156, Int.ofNat 175622975, Int.ofNat 27334338, Int.negSucc 45654851, Int.ofNat 2869458, Int.ofNat 8089867, Int.negSucc 1945648,
    Int.negSucc 935140, Int.ofNat 444438, Int.ofNat 49852, Int.negSucc 63549, Int.ofNat 4753, Int.ofNat 6037, Int.negSucc 1447, Int.negSucc 332,
    Int.ofNat 178, Int.negSucc 0, Int.negSucc 13, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 192770317, Int.negSucc 282299973, Int.ofNat 203810071, Int.negSucc 106568121, Int.negSucc 326723603, Int.ofNat 212928868, Int.negSucc 1121129529, Int.ofNat 599762437,
    Int.negSucc 1923500864, Int.ofNat 933460467, Int.negSucc 2245667183, Int.ofNat 1087235517, Int.negSucc 1568687607, Int.ofNat 972552194, Int.ofNat 8910983, Int.ofNat 522823925,
    Int.ofNat 1170828963, Int.negSucc 248957037, Int.ofNat 443777905, Int.negSucc 812946951, Int.negSucc 848229733, Int.negSucc 239411787, Int.ofNat 371220240, Int.ofNat 486459132,
    Int.ofNat 1043226407, Int.negSucc 396187666, Int.negSucc 1906213694, Int.ofNat 728827517, Int.ofNat 1389731448, Int.negSucc 763319244, Int.negSucc 541623237, Int.ofNat 444485953,
    Int.ofNat 105153297, Int.negSucc 163730610, Int.ofNat 2917287, Int.ofNat 40572825, Int.negSucc 8298395, Int.negSucc 6749331, Int.ofNat 2748841, Int.ofNat 660026,
    Int.negSucc 540253, Int.negSucc 3072, Int.ofNat 71747, Int.negSucc 11340, Int.negSucc 6297, Int.ofNat 2192, Int.ofNat 273, Int.negSucc 242,
    Int.ofNat 13, Int.ofNat 17, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1611951392, Int.ofNat 5136666966, Int.negSucc 2848315652, Int.ofNat 4687488691, Int.negSucc 1720196104, Int.ofNat 3649265701, Int.ofNat 67688541, Int.ofNat 1843972802,
    Int.ofNat 2089068490, Int.negSucc 703794197, Int.ofNat 3427327229, Int.negSucc 3381925027, Int.ofNat 3066780023, Int.negSucc 4716195120, Int.ofNat 1094894975, Int.negSucc 3024742951,
    Int.negSucc 474236535, Int.ofNat 1140713868, Int.ofNat 93850844, Int.ofNat 3020436015, Int.ofNat 441400689, Int.negSucc 562315195, Int.negSucc 1698929834, Int.negSucc 1445290255,
    Int.negSucc 590819027, Int.ofNat 3105331221, Int.ofNat 2191193865, Int.negSucc 3928625324, Int.negSucc 1148898767, Int.ofNat 2828011680, Int.negSucc 20041269, Int.negSucc 1242999464,
    Int.ofNat 275309155, Int.ofNat 348231246, Int.negSucc 149998816, Int.negSucc 59232560, Int.ofNat 45760890, Int.ofNat 3645836, Int.negSucc 9262359, Int.ofNat 1039188,
    Int.ofNat 1272358, Int.negSucc 370234, Int.negSucc 106834, Int.ofNat 63605, Int.ofNat 1747, Int.negSucc 7060, Int.ofNat 962, Int.ofNat 500,
    Int.negSucc 162, Int.negSucc 15, Int.ofNat 14, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1242241043, Int.negSucc 4195246211, Int.ofNat 2313726314, Int.negSucc 3949705361, Int.ofNat 1787106925, Int.negSucc 3311625758, Int.ofNat 910548276, Int.negSucc 2066184672,
    Int.negSucc 167618653, Int.negSucc 141483684, Int.negSucc 1070044115, Int.ofNat 2028786997, Int.negSucc 1351117834, Int.ofNat 3243532284, Int.negSucc 982528031, Int.ofNat 2133566095,
    Int.negSucc 575084351, Int.negSucc 790871029, Int.negSucc 417750956, Int.negSucc 1886649001, Int.ofNat 334231780, Int.ofNat 698443130, Int.ofNat 1109374137, Int.ofNat 793563696,
    Int.negSucc 324277948, Int.negSucc 2308854209, Int.negSucc 307933525, Int.ofNat 2756986935, Int.negSucc 173298271, Int.negSucc 1789314526, Int.ofNat 473497426, Int.ofNat 694952466,
    Int.negSucc 326678424, Int.negSucc 161359139, Int.ofNat 127156745, Int.ofNat 16555474, Int.negSucc 32514896, Int.ofNat 2632199, Int.ofNat 5670798, Int.negSucc 1469957,
    Int.negSucc 639693, Int.ofNat 324442, Int.ofNat 30998, Int.negSucc 45560, Int.ofNat 3918, Int.ofNat 4257, Int.negSucc 1075, Int.negSucc 227,
    Int.ofNat 129, Int.negSucc 1, Int.negSucc 9, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 115150125, Int.negSucc 249075867, Int.ofNat 101855203, Int.negSucc 130700438, Int.negSucc 271497105, Int.ofNat 87144793, Int.negSucc 824788303, Int.ofNat 358907725,
    Int.negSucc 1370184977, Int.ofNat 611641993, Int.negSucc 1560527687, Int.ofNat 762292580, Int.negSucc 1046242804, Int.ofNat 729692627, Int.ofNat 60181741, Int.ofNat 416950898,
    Int.ofNat 804941106, Int.negSucc 190104726, Int.ofNat 234298559, Int.negSucc 624762828, Int.negSucc 586968126, Int.negSucc 138935078, Int.ofNat 341322425, Int.ofNat 382449176,
    Int.ofNat 644695053, Int.negSucc 353758500, Int.negSucc 1280186444, Int.ofNat 573093964, Int.ofNat 943792156, Int.negSucc 567729978, Int.negSucc 365034194, Int.ofNat 323616815,
    Int.ofNat 67783709, Int.negSucc 117968533, Int.ofNat 3967526, Int.ofNat 29038716, Int.negSucc 6307782, Int.negSucc 4800056, Int.ofNat 2025215, Int.ofNat 463497,
    Int.negSucc 394138, Int.negSucc 540, Int.ofNat 52165, Int.negSucc 8360, Int.negSucc 4582, Int.ofNat 1599, Int.ofNat 201, Int.negSucc 177,
    Int.ofNat 9, Int.ofNat 12, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 854040279, Int.ofNat 2884296192, Int.negSucc 1519079847, Int.ofNat 2651274562, Int.negSucc 951378345, Int.ofNat 2100077367, Int.negSucc 52216550, Int.ofNat 1117385104,
    Int.ofNat 962761884, Int.negSucc 298167632, Int.ofNat 1636054501, Int.negSucc 1806370563, Int.ofNat 1477062949, Int.negSucc 2562755720, Int.ofNat 562164809, Int.negSucc 1616045643,
    Int.negSucc 117700473, Int.ofNat 670756677, Int.ofNat 161108073, Int.ofNat 1597590691, Int.ofNat 141569501, Int.negSucc 418067870, Int.negSucc 950482484, Int.negSucc 719585927,
    Int.negSucc 153170242, Int.ofNat 1722652552, Int.ofNat 952561811, Int.negSucc 2155518575, Int.negSucc 444725433, Int.ofNat 1517714233, Int.negSucc 93492343, Int.negSucc 652478747,
    Int.ofNat 174044651, Int.ofNat 177867648, Int.negSucc 86021002, Int.negSucc 28704654, Int.ofNat 25236407, Int.ofNat 1249471, Int.negSucc 4978066, Int.ofNat 672217,
    Int.ofNat 666379, Int.negSucc 211633, Int.negSucc 53377, Int.ofNat 35035, Int.ofNat 390, Int.negSucc 3799, Int.ofNat 567, Int.ofNat 262,
    Int.negSucc 90, Int.negSucc 7, Int.ofNat 7, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 458640900, Int.negSucc 1683827738, Int.ofNat 893216948, Int.negSucc 1620058544, Int.ofNat 811781671, Int.negSucc 1422450916, Int.ofNat 654917801, Int.negSucc 983161293,
    Int.ofNat 419760886, Int.negSucc 249461788, Int.ofNat 136815115, Int.ofNat 612157900, Int.negSucc 147178480, Int.ofNat 1106651438, Int.negSucc 401449314, Int.ofNat 700625299,
    Int.negSucc 538271681, Int.negSucc 318858615, Int.negSucc 286171080, Int.negSucc 538581810, Int.ofNat 356968087, Int.ofNat 409114366, Int.ofNat 348879390, Int.ofNat 139827950,
    Int.negSucc 391292939, Int.negSucc 834886294, Int.ofNat 367435909, Int.ofNat 959651244, Int.negSucc 441011507, Int.negSucc 551569143, Int.ofNat 344463441, Int.ofNat 176242282,
    Int.negSucc 166654926, Int.negSucc 25209735, Int.ofNat 53364987, Int.negSucc 3622270, Int.negSucc 11693495, Int.ofNat 2881896, Int.ofNat 1708819, Int.negSucc 797509,
    Int.negSucc 135086, Int.ofNat 139284, Int.negSucc 4814, Int.negSucc 16604, Int.ofNat 3224, Int.ofNat 1276, Int.negSucc 523, Int.negSucc 38,
    Int.ofNat 51, Int.negSucc 4, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LHA_l3d_c2_snd_p2 : List (List Int) := [
  [
    Int.ofNat 211779532, Int.negSucc 713167747, Int.ofNat 329192660, Int.negSucc 617981900, Int.ofNat 52015460, Int.negSucc 416963279, Int.negSucc 367506036, Int.negSucc 102882998,
    Int.negSucc 800089573, Int.ofNat 299488076, Int.negSucc 1000261968, Int.ofNat 690300085, Int.negSucc 724519419, Int.ofNat 856227447, Int.negSucc 59282238, Int.ofNat 536375666,
    Int.ofNat 365236724, Int.negSucc 221076943, Int.ofNat 29279260, Int.negSucc 624112338, Int.negSucc 279660002, Int.ofNat 33962372, Int.ofNat 383009703, Int.ofNat 337735416,
    Int.ofNat 264879317, Int.negSucc 541318112, Int.negSucc 719066373, Int.ofNat 714415793, Int.ofNat 484746709, Int.negSucc 568335163, Int.negSucc 132987161, Int.ofNat 277882431,
    Int.negSucc 8258187, Int.negSucc 88659932, Int.ofNat 19899345, Int.ofNat 18708434, Int.negSucc 8041013, Int.negSucc 2378295, Int.ofNat 1926767, Int.ofNat 68362,
    Int.negSucc 312583, Int.ofNat 42805, Int.ofNat 34317, Int.negSucc 10837, Int.negSucc 2156, Int.ofNat 1485, Int.negSucc 20, Int.negSucc 132,
    Int.ofNat 22, Int.ofNat 7, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 335844503, Int.ofNat 1289004758, Int.negSucc 621521640, Int.ofNat 1214892041, Int.negSucc 468885416, Int.ofNat 1019431147, Int.negSucc 221695920, Int.ofNat 633100204,
    Int.ofNat 68241484, Int.ofNat 32288129, Int.ofNat 288350585, Int.negSucc 641908203, Int.ofNat 328563875, Int.negSucc 1000457480, Int.ofNat 227565607, Int.negSucc 615340427,
    Int.ofNat 185376580, Int.ofNat 302759385, Int.ofNat 194040624, Int.ofNat 562264618, Int.negSucc 107932920, Int.negSucc 293125590, Int.negSucc 381659415, Int.negSucc 200610390,
    Int.ofNat 167161124, Int.ofNat 721628010, Int.ofNat 25491868, Int.negSucc 864251762, Int.ofNat 96389803, Int.ofNat 556274690, Int.negSucc 163157363, Int.negSucc 215013847,
    Int.ofNat 105653671, Int.ofNat 49928602, Int.negSucc 40367973, Int.negSucc 5190134, Int.ofNat 10284089, Int.negSucc 785706, Int.negSucc 1805267, Int.ofNat 449884,
    Int.ofNat 208490, Int.negSucc 100401, Int.negSucc 11372, Int.ofNat 14306, Int.negSucc 987, Int.negSucc 1373, Int.ofNat 313, Int.ofNat 78,
    Int.negSucc 39, Int.negSucc 0, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 39391407, Int.negSucc 244801862, Int.ofNat 114145604, Int.negSucc 266652785, Int.ofNat 215425377, Int.negSucc 290730725, Int.ofNat 360914149, Int.negSucc 282615779,
    Int.ofNat 494080343, Int.negSucc 212969583, Int.ofNat 513240051, Int.negSucc 96417532, Int.ofNat 313146741, Int.negSucc 11939006, Int.negSucc 76899137, Int.negSucc 23954388,
    Int.negSucc 348823568, Int.negSucc 33640027, Int.negSucc 136745210, Int.ofNat 108052815, Int.ofNat 247993754, Int.ofNat 156100717, Int.negSucc 38500474, Int.negSucc 124423113,
    Int.negSucc 278687712, Int.negSucc 41413185, Int.ofNat 476141897, Int.ofNat 7933699, Int.negSucc 384631643, Int.ofNat 67777862, Int.ofNat 183130855, Int.negSucc 65241154,
    Int.negSucc 54546234, Int.ofNat 31293430, Int.ofNat 9535206, Int.negSucc 9597024, Int.negSucc 437011, Int.ofNat 2030092, Int.negSucc 265934, Int.negSucc 298255,
    Int.ofNat 90188, Int.ofNat 27887, Int.negSucc 16278, Int.negSucc 839, Int.ofNat 1963, Int.negSucc 211, Int.negSucc 159, Int.ofNat 42,
    Int.ofNat 7, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 154875412, Int.negSucc 579765228, Int.ofNat 266266783, Int.negSucc 530900487, Int.ofNat 137337896, Int.negSucc 416582435, Int.negSucc 61382873, Int.negSucc 214484487,
    Int.negSucc 273913500, Int.ofNat 76207823, Int.negSucc 391614309, Int.ofNat 387988626, Int.negSucc 309805288, Int.ofNat 546845770, Int.negSucc 72428508, Int.ofNat 346172937,
    Int.ofNat 62737129, Int.negSucc 150435010, Int.negSucc 54919247, Int.negSucc 359276638, Int.negSucc 57975108, Int.ofNat 90623982, Int.ofNat 237242758, Int.ofNat 171068316,
    Int.ofNat 24551099, Int.negSucc 378508852, Int.negSucc 225573049, Int.ofNat 467993607, Int.ofNat 123064236, Int.negSucc 334126705, Int.ofNat 3751032, Int.ofNat 147422864,
    Int.negSucc 31769582, Int.negSucc 41919388, Int.ofNat 17382960, Int.ofNat 7399653, Int.negSucc 5366921, Int.negSucc 552403, Int.ofNat 1106339, Int.negSucc 98596,
    Int.negSucc 156730, Int.ofNat 40608, Int.ofNat 14136, Int.negSucc 7305, Int.negSucc 438, Int.ofNat 844, Int.negSucc 89, Int.negSucc 63,
    Int.ofNat 17, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 68087283, Int.ofNat 378204117, Int.negSucc 145971327, Int.ofNat 377634166, Int.negSucc 173302069, Int.ofNat 356164156, Int.negSucc 210669175, Int.ofNat 280155699,
    Int.negSucc 240888693, Int.ofNat 126671985, Int.negSucc 231122510, Int.negSucc 70410024, Int.negSucc 136715439, Int.negSucc 189183738, Int.ofNat 54114475, Int.negSucc 103594149,
    Int.ofNat 224569195, Int.ofNat 89551420, Int.ofNat 140080997, Int.ofNat 55089672, Int.negSucc 154234533, Int.negSucc 159834600, Int.negSucc 77310043, Int.ofNat 28465708,
    Int.ofNat 213161475, Int.ofNat 174805275, Int.negSucc 275684796, Int.negSucc 180932135, Int.ofNat 237945313, Int.ofNat 75092575, Int.negSucc 134217102, Int.negSucc 7961249,
    Int.ofNat 50807902, Int.negSucc 6618700, Int.negSucc 13183585, Int.ofNat 3976166, Int.ofNat 2294344, Int.negSucc 1199666, Int.negSucc 226254, Int.ofNat 240082,
    Int.negSucc 3471, Int.negSucc 33723, Int.ofNat 5719, Int.ofNat 3228, Int.negSucc 1137, Int.negSucc 168, Int.ofNat 136, Int.negSucc 4,
    Int.negSucc 10, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 63789804, Int.ofNat 179756804, Int.negSucc 96240068, Int.ofNat 150481825, Int.negSucc 4105584, Int.ofNat 91230081, Int.ofNat 135725159, Int.ofNat 3809754,
    Int.ofNat 280793977, Int.negSucc 102241635, Int.ofNat 348849846, Int.negSucc 202534848, Int.ofNat 254491990, Int.negSucc 247974653, Int.ofNat 19304358, Int.negSucc 168543390,
    Int.negSucc 143107752, Int.ofNat 47294324, Int.negSucc 30655587, Int.ofNat 198281766, Int.ofNat 107556841, Int.ofNat 22354331, Int.negSucc 111832081, Int.negSucc 123267864,
    Int.negSucc 112857842, Int.ofNat 153557853, Int.ofNat 267139879, Int.negSucc 203982593, Int.negSucc 187186091, Int.ofNat 170528779, Int.ofNat 60735391, Int.negSucc 86972195,
    Int.negSucc 4365506, Int.ofNat 28889452, Int.negSucc 4474531, Int.negSucc 6418081, Int.ofNat 2214471, Int.ofNat 903924, Int.negSucc 571998, Int.negSucc 52547,
    Int.ofNat 97642, Int.negSucc 9010, Int.negSucc 11334, Int.ofNat 2951, Int.ofNat 800, Int.negSucc 436, Int.negSucc 9, Int.ofNat 41,
    Int.negSucc 5, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 46329027, Int.negSucc 251061855, Int.ofNat 91523932, Int.negSucc 245221346, Int.ofNat 87676989, Int.negSucc 221727713, Int.ofNat 80605018, Int.negSucc 161414782,
    Int.ofNat 70908875, Int.negSucc 52352947, Int.ofNat 58009563, Int.ofNat 81940116, Int.ofNat 32259659, Int.ofNat 161088622, Int.negSucc 24326802, Int.ofNat 95433559,
    Int.negSucc 95896029, Int.negSucc 63847931, Int.negSucc 82175963, Int.negSucc 76564041, Int.ofNat 63552614, Int.ofNat 90379162, Int.ofNat 76511094, Int.ofNat 12196932,
    Int.negSucc 106398161, Int.negSucc 136883845, Int.ofNat 105510983, Int.ofNat 149558230, Int.negSucc 97369971, Int.negSucc 80661628, Int.ofNat 63667874, Int.ofNat 23858642,
    Int.negSucc 27952999, Int.negSucc 2733951, Int.ofNat 8459012, Int.negSucc 782494, Int.negSucc 1791354, Int.ofNat 463501, Int.ofNat 257366, Int.negSucc 121025,
    Int.negSucc 20680, Int.ofNat 20648, Int.negSucc 493, Int.negSucc 2451, Int.ofNat 430, Int.ofNat 193, Int.negSucc 71, Int.negSucc 7,
    Int.ofNat 7, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23683865, Int.negSucc 27674495, Int.ofNat 30071988, Int.negSucc 12930495, Int.negSucc 20701446, Int.ofNat 13450795, Int.negSucc 97656550, Int.ofNat 44771958,
    Int.negSucc 177380422, Int.ofNat 72169612, Int.negSucc 213529550, Int.ofNat 89057964, Int.negSucc 154627270, Int.ofNat 91928830, Int.negSucc 6055027, Int.ofNat 67878541,
    Int.ofNat 108319349, Int.negSucc 6082071, Int.ofNat 43123476, Int.negSucc 89319237, Int.negSucc 78891625, Int.negSucc 41230366, Int.ofNat 39103805, Int.ofNat 66814095,
    Int.ofNat 96273929, Int.negSucc 45806456, Int.negSucc 182473314, Int.ofNat 70222461, Int.ofNat 134506997, Int.negSucc 71856305, Int.negSucc 53083704, Int.ofNat 41730295,
    Int.ofNat 10737890, Int.negSucc 15375586, Int.ofNat 6181, Int.ofNat 3819198, Int.negSucc 710364, Int.negSucc 640360, Int.ofNat 243601, Int.ofNat 64567,
    Int.negSucc 48307, Int.negSucc 979, Int.ofNat 6434, Int.negSucc 930, Int.negSucc 566, Int.ofNat 186, Int.ofNat 25, Int.negSucc 20,
    Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def cd_LHA_l3d_c2_snd_p3 : List (List Int) := [
  [
    Int.negSucc 24133292, Int.ofNat 117345807, Int.negSucc 44517785, Int.ofNat 112140920, Int.negSucc 33338914, Int.ofNat 96995224, Int.negSucc 16038627, Int.ofNat 64473529,
    Int.ofNat 2492392, Int.ofNat 10662308, Int.ofNat 13737636, Int.negSucc 52930693, Int.ofNat 12838832, Int.negSucc 89564200, Int.ofNat 10103870, Int.negSucc 55910948,
    Int.ofNat 22547199, Int.ofNat 30042156, Int.ofNat 30535685, Int.ofNat 51819419, Int.negSucc 13538962, Int.negSucc 33352453, Int.negSucc 43385060, Int.negSucc 18710532,
    Int.ofNat 31557168, Int.ofNat 71017662, Int.negSucc 14278532, Int.negSucc 80849640, Int.ofNat 18856983, Int.ofNat 49919943, Int.negSucc 18658505, Int.negSucc 18651841,
    Int.ofNat 10515485, Int.ofNat 4164999, Int.negSucc 3792445, Int.negSucc 384227, Int.ofNat 937900, Int.negSucc 83085, Int.negSucc 162028, Int.ofNat 41341,
    Int.ofNat 18619, Int.negSucc 8979, Int.negSucc 1042, Int.ofNat 1268, Int.negSucc 78, Int.negSucc 122, Int.ofNat 26, Int.ofNat 7,
    Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 6472094, Int.negSucc 9091965, Int.negSucc 6051542, Int.negSucc 14640344, Int.ofNat 14177550, Int.negSucc 23504018, Int.ofNat 44863857, Int.negSucc 31365765,
    Int.ofNat 76748376, Int.negSucc 33581588, Int.ofNat 91122000, Int.negSucc 29340360, Int.ofNat 66113415, Int.negSucc 23891464, Int.ofNat 1663788, Int.negSucc 19655527,
    Int.negSucc 51447332, Int.negSucc 3178378, Int.negSucc 25151412, Int.ofNat 29564502, Int.ofNat 36927368, Int.ofNat 24625233, Int.negSucc 8599029, Int.negSucc 25879933,
    Int.negSucc 48606198, Int.ofNat 6831800, Int.ofNat 82991140, Int.negSucc 15791815, Int.negSucc 62539811, Int.ofNat 22252646, Int.ofNat 26696263, Int.negSucc 14818306,
    Int.negSucc 6628025, Int.ofNat 5949978, Int.ofNat 691832, Int.negSucc 1594645, Int.ofNat 138430, Int.ofNat 293752, Int.negSucc 76522, Int.negSucc 35521,
    Int.ofNat 17605, Int.ofNat 2038, Int.negSucc 2600, Int.ofNat 176, Int.ofNat 259, Int.negSucc 58, Int.negSucc 15, Int.ofNat 7,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 9870534, Int.negSucc 41172156, Int.ofNat 17171937, Int.negSucc 38322060, Int.ofNat 9570562, Int.negSucc 31283543, Int.negSucc 2074450, Int.negSucc 18091615,
    Int.negSucc 14351922, Int.ofNat 1890261, Int.negSucc 20887467, Int.ofNat 24353912, Int.negSucc 16119334, Int.ofNat 36827312, Int.negSucc 3865401, Int.ofNat 23877246,
    Int.ofNat 757665, Int.negSucc 10378509, Int.negSucc 6855923, Int.negSucc 24123378, Int.negSucc 1512958, Int.ofNat 7860041, Int.ofNat 17437069, Int.ofNat 11425810,
    Int.negSucc 3152619, Int.negSucc 27168355, Int.negSucc 9200300, Int.ofNat 32273539, Int.ofNat 4014159, Int.negSucc 22098709, Int.ofNat 2145935, Int.ofNat 9392574,
    Int.negSucc 2675618, Int.negSucc 2559715, Int.ofNat 1261307, Int.ofNat 419413, Int.negSucc 366026, Int.negSucc 21250, Int.ofNat 72446, Int.negSucc 8819,
    Int.negSucc 9871, Int.ofNat 2910, Int.ofNat 836, Int.negSucc 492, Int.negSucc 16, Int.ofNat 54, Int.negSucc 6, Int.negSucc 3,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 809958, Int.ofNat 8968465, Int.negSucc 316293, Int.ofNat 10422196, Int.negSucc 5993745, Int.ofNat 12387340, Int.negSucc 14602431, Int.ofNat 13129611,
    Int.negSucc 23550579, Int.ofNat 10991999, Int.negSucc 27501712, Int.ofNat 6315773, Int.negSucc 19908070, Int.ofNat 2668899, Int.negSucc 120731, Int.ofNat 3126397,
    Int.ofNat 17100908, Int.ofNat 2600103, Int.ofNat 9516279, Int.negSucc 6380265, Int.negSucc 12131162, Int.negSucc 9433378, Int.ofNat 259623, Int.ofNat 6993329,
    Int.ofNat 16835715, Int.ofNat 1692424, Int.negSucc 26523174, Int.ofNat 586277, Int.ofNat 20382658, Int.negSucc 4238015, Int.negSucc 9252394, Int.ofNat 3594762,
    Int.ofNat 2606003, Int.negSucc 1618294, Int.negSucc 414097, Int.ofNat 472032, Int.ofNat 6737, Int.negSucc 94985, Int.ofNat 15069, Int.ofNat 13119,
    Int.negSucc 4446, Int.negSucc 1098, Int.ofNat 745, Int.ofNat 12, Int.negSucc 83, Int.ofNat 11, Int.ofNat 6, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3096699, Int.ofNat 10883262, Int.negSucc 5119006, Int.ofNat 9798580, Int.negSucc 1947218, Int.ofNat 7379275, Int.ofNat 2901415, Int.ofNat 3315044,
    Int.ofNat 8001376, Int.negSucc 2317845, Int.ofNat 10604211, Int.negSucc 8282608, Int.ofNat 8001919, Int.negSucc 11421169, Int.ofNat 1209339, Int.negSucc 7623043,
    Int.negSucc 2934597, Int.ofNat 2680334, Int.ofNat 507161, Int.ofNat 8205330, Int.ofNat 2372025, Int.negSucc 839502, Int.negSucc 5218697, Int.negSucc 4511625,
    Int.negSucc 1761136, Int.ofNat 7828853, Int.ofNat 6974421, Int.negSucc 9721638, Int.negSucc 4438328, Int.ofNat 7267420, Int.ofNat 827312, Int.negSucc 3372980,
    Int.ofNat 385991, Int.ofNat 1020093, Int.negSucc 311074, Int.negSucc 199766, Int.ofNat 108221, Int.ofNat 21322, Int.negSucc 24008, Int.ofNat 568,
    Int.ofNat 3647, Int.negSucc 696, Int.negSucc 367, Int.ofNat 145, Int.ofNat 18, Int.negSucc 18, Int.ofNat 1, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 217397, Int.negSucc 3866397, Int.ofNat 796203, Int.negSucc 4099069, Int.ofNat 1852837, Int.negSucc 4281790, Int.ofNat 3449063, Int.negSucc 3915180,
    Int.ofNat 5098762, Int.negSucc 2573770, Int.ofNat 5776223, Int.negSucc 518559, Int.ofNat 4132586, Int.ofNat 874983, Int.negSucc 140172, Int.ofNat 230330,
    Int.negSucc 4098251, Int.negSucc 1053209, Int.negSucc 2571909, Int.ofNat 547269, Int.ofNat 2867263, Int.ofNat 2597569, Int.ofNat 648985, Int.negSucc 1218418,
    Int.negSucc 4185909, Int.negSucc 1525531, Int.ofNat 6017953, Int.ofNat 1187487, Int.negSucc 4753034, Int.ofNat 112554, Int.ofNat 2321878, Int.negSucc 480902,
    Int.negSucc 739533, Int.ofNat 285342, Int.ofNat 152010, Int.negSucc 96744, Int.negSucc 16718, Int.ofNat 22077, Int.negSucc 654, Int.negSucc 3535,
    Int.ofNat 667, Int.ofNat 385, Int.negSucc 145, Int.negSucc 23, Int.ofNat 19, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 731986, Int.negSucc 2112002, Int.ofNat 1149306, Int.negSucc 1812074, Int.ofNat 221548, Int.negSucc 1191621, Int.negSucc 1194951, Int.negSucc 246782,
    Int.negSucc 2682921, Int.ofNat 941359, Int.negSucc 3423413, Int.ofNat 2105429, Int.negSucc 2558343, Int.ofNat 2669199, Int.negSucc 285681, Int.ofNat 1828379,
    Int.ofNat 1304343, Int.negSucc 505581, Int.ofNat 253608, Int.negSucc 2080952, Int.negSucc 990198, Int.negSucc 167421, Int.ofNat 1174267, Int.ofNat 1272344,
    Int.ofNat 1040837, Int.negSucc 1690844, Int.negSucc 2574489, Int.ofNat 2205546, Int.ofNat 1768515, Int.negSucc 1793110, Int.negSucc 534997, Int.ofNat 893608,
    Int.ofNat 11296, Int.negSucc 290191, Int.ofNat 54403, Int.ofNat 62635, Int.negSucc 24090, Int.negSucc 8352, Int.ofNat 5965, Int.ofNat 362,
    Int.negSucc 987, Int.ofNat 115, Int.ofNat 110, Int.negSucc 32, Int.negSucc 7, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 153348, Int.ofNat 1128076, Int.negSucc 339897, Int.ofNat 1135222, Int.negSucc 435669, Int.ofNat 1086066, Int.negSucc 577571, Int.ofNat 873251,
    Int.negSucc 719317, Int.ofNat 417601, Int.negSucc 755941, Int.negSucc 186515, Int.negSucc 520528, Int.negSucc 563208, Int.ofNat 76761, Int.negSucc 306079,
    Int.ofNat 695902, Int.ofNat 295742, Int.ofNat 510163, Int.ofNat 173562, Int.negSucc 476146, Int.negSucc 531276, Int.negSucc 298998, Int.ofNat 83938,
    Int.ofNat 745190, Int.ofNat 562116, Int.negSucc 924402, Int.negSucc 563284, Int.ofNat 769030, Int.ofNat 227430, Int.negSucc 422435, Int.negSucc 22250,
    Int.ofNat 157028, Int.negSucc 20527, Int.negSucc 40263, Int.ofNat 11993, Int.ofNat 6971, Int.negSucc 3574, Int.negSucc 696, Int.ofNat 709,
    Int.negSucc 5, Int.negSucc 99, Int.ofNat 15, Int.ofNat 9, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_LHA_l3d_c2_snd_p4 : List (List Int) := [
  [
    Int.negSucc 126845, Int.ofNat 274611, Int.negSucc 186229, Int.ofNat 213366, Int.ofNat 12413, Int.ofNat 95133, Int.ofNat 315198, Int.negSucc 66609,
    Int.ofNat 632457, Int.negSucc 244923, Int.ofNat 786211, Int.negSucc 398296, Int.ofNat 582249, Int.negSucc 460666, Int.ofNat 47892, Int.negSucc 325124,
    Int.negSucc 353396, Int.ofNat 62888, Int.negSucc 119118, Int.ofNat 393319, Int.ofNat 261343, Int.ofNat 103235, Int.negSucc 194806, Int.negSucc 264885,
    Int.negSucc 308184, Int.ofNat 263812, Int.ofNat 638714, Int.negSucc 367368, Int.negSucc 456175, Int.ofNat 329291, Int.ofNat 162987, Int.negSucc 176144,
    Int.negSucc 22963, Int.ofNat 60858, Int.negSucc 5601, Int.negSucc 14130, Int.ofNat 3911, Int.ofNat 2143, Int.negSucc 1104, Int.negSucc 165,
    Int.ofNat 198, Int.negSucc 10, Int.negSucc 24, Int.ofNat 5, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 46673, Int.negSucc 242510, Int.ofNat 89651, Int.negSucc 234874, Int.ofNat 78364, Int.negSucc 208821, Int.ofNat 60254, Int.negSucc 147064,
    Int.ofNat 39641, Int.negSucc 39413, Int.ofNat 23068, Int.ofNat 90991, Int.ofNat 8743, Int.ofNat 167153, Int.negSucc 22334, Int.ofNat 101286,
    Int.negSucc 74633, Int.negSucc 61918, Int.negSucc 73141, Int.negSucc 86918, Int.ofNat 48324, Int.ofNat 80228, Int.ofNat 80166, Int.ofNat 22263,
    Int.negSucc 88218, Int.negSucc 137958, Int.ofNat 73712, Int.ofNat 153356, Int.negSucc 72574, Int.negSucc 87810, Int.ofNat 52552, Int.ofNat 29115,
    Int.negSucc 24947, Int.negSucc 4976, Int.ofNat 8042, Int.negSucc 148, Int.negSucc 1812, Int.ofNat 339, Int.ofNat 282, Int.negSucc 104,
    Int.negSucc 27, Int.ofNat 19, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14870, Int.negSucc 14400, Int.ofNat 19091, Int.negSucc 5269, Int.negSucc 12207, Int.ofNat 10923, Int.negSucc 59782, Int.ofNat 29758,
    Int.negSucc 109382, Int.ofNat 45488, Int.negSucc 132501, Int.ofNat 54179, Int.negSucc 96943, Int.ofNat 54685, Int.negSucc 4893, Int.ofNat 40569,
    Int.ofNat 67769, Int.negSucc 2662, Int.ofNat 28832, Int.negSucc 53708, Int.negSucc 49242, Int.negSucc 27023, Int.ofNat 21971, Int.ofNat 40682,
    Int.ofNat 61939, Int.negSucc 25923, Int.negSucc 114572, Int.ofNat 41076, Int.ofNat 84371, Int.negSucc 43130, Int.negSucc 33527, Int.ofNat 25341,
    Int.ofNat 6950, Int.negSucc 9402, Int.negSucc 96, Int.ofNat 2349, Int.negSucc 415, Int.negSucc 396, Int.ofNat 146, Int.ofNat 40,
    Int.negSucc 29, Int.negSucc 0, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 9417, Int.ofNat 39305, Int.negSucc 16757, Int.ofNat 36812, Int.negSucc 10579, Int.ofNat 30470, Int.negSucc 1014, Int.ofNat 18266,
    Int.ofNat 9285, Int.negSucc 513, Int.ofNat 15286, Int.negSucc 21721, Int.ofNat 12636, Int.negSucc 33384, Int.ofNat 4388, Int.negSucc 21224,
    Int.ofNat 1860, Int.ofNat 9849, Int.ofNat 6884, Int.ofNat 20837, Int.negSucc 454, Int.negSucc 8410, Int.negSucc 15166, Int.negSucc 9070,
    Int.ofNat 4484, Int.ofNat 24688, Int.ofNat 5100, Int.negSucc 29263, Int.negSucc 884, Int.ofNat 19547, Int.negSucc 3301, Int.negSucc 8041,
    Int.ofNat 2843, Int.ofNat 2088, Int.negSucc 1220, Int.negSucc 307, Int.ofNat 336, Int.ofNat 3, Int.negSucc 63, Int.ofNat 10,
    Int.ofNat 8, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 792, Int.negSucc 3082, Int.negSucc 391, Int.negSucc 4011, Int.ofNat 3102, Int.negSucc 5412, Int.ofNat 8384, Int.negSucc 6424,
    Int.ofNat 13834, Int.negSucc 6169, Int.ofNat 16188, Int.negSucc 4642, Int.ofNat 11608, Int.negSucc 3214, Int.ofNat 44, Int.negSucc 2822,
    Int.negSucc 9533, Int.negSucc 867, Int.negSucc 4783, Int.ofNat 4691, Int.ofNat 6813, Int.ofNat 4741, Int.negSucc 1108, Int.negSucc 4403,
    Int.negSucc 9014, Int.ofNat 403, Int.ofNat 15011, Int.negSucc 1890, Int.negSucc 11433, Int.ofNat 3411, Int.ofNat 5014, Int.negSucc 2445,
    Int.negSucc 1316, Int.ofNat 1022, Int.ofNat 169, Int.negSucc 283, Int.ofNat 13, Int.ofNat 54, Int.negSucc 11, Int.negSucc 6,
    Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1362, Int.negSucc 4757, Int.ofNat 2289, Int.negSucc 4299, Int.ofNat 999, Int.negSucc 3268, Int.negSucc 982, Int.negSucc 1517,
    Int.negSucc 3090, Int.ofNat 922, Int.negSucc 4220, Int.ofNat 3500, Int.negSucc 3269, Int.ofNat 4828, Int.negSucc 612, Int.ofNat 3166,
    Int.ofNat 1052, Int.negSucc 1177, Int.negSucc 226, Int.negSucc 3366, Int.negSucc 866, Int.ofNat 455, Int.ofNat 2117, Int.ofNat 1777,
    Int.ofNat 668, Int.negSucc 3284, Int.negSucc 2734, Int.ofNat 4097, Int.ofNat 1679, Int.negSucc 3032, Int.negSucc 249, Int.ofNat 1389,
    Int.negSucc 194, Int.negSucc 413, Int.ofNat 137, Int.ofNat 78, Int.negSucc 46, Int.negSucc 7, Int.ofNat 10, Int.negSucc 0,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 96, Int.ofNat 994, Int.negSucc 273, Int.ofNat 1040, Int.negSucc 506, Int.ofNat 1064, Int.negSucc 854, Int.ofNat 947,
    Int.negSucc 1201, Int.ofNat 592, Int.negSucc 1316, Int.ofNat 72, Int.negSucc 902, Int.negSucc 269, Int.ofNat 88, Int.negSucc 94,
    Int.ofNat 968, Int.ofNat 253, Int.ofNat 576, Int.negSucc 98, Int.negSucc 677, Int.negSucc 605, Int.negSucc 144, Int.ofNat 275,
    Int.ofNat 948, Int.ofNat 386, Int.negSucc 1372, Int.negSucc 323, Int.ofNat 1101, Int.ofNat 6, Int.negSucc 548, Int.ofNat 99,
    Int.ofNat 178, Int.negSucc 64, Int.negSucc 37, Int.ofNat 22, Int.ofNat 4, Int.negSucc 5, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 141, Int.ofNat 405, Int.negSucc 223, Int.ofNat 347, Int.negSucc 48, Int.ofNat 228, Int.ofNat 218, Int.ofNat 46,
    Int.ofNat 500, Int.negSucc 181, Int.ofNat 643, Int.negSucc 403, Int.ofNat 484, Int.negSucc 506, Int.ofNat 59, Int.negSucc 341,
    Int.negSucc 242, Int.ofNat 99, Int.negSucc 50, Int.ofNat 388, Int.ofNat 184, Int.ofNat 26, Int.negSucc 216, Int.negSucc 233,
    Int.negSucc 199, Int.ofNat 316, Int.ofNat 484, Int.negSucc 416, Int.negSucc 330, Int.ofNat 338, Int.ofNat 98, Int.negSucc 168,
    Int.negSucc 1, Int.ofNat 54, Int.negSucc 10, Int.negSucc 11, Int.ofNat 4, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def cd_LHA_l3d_c2_snd_p5 : List (List Int) := [
  [
    Int.ofNat 30, Int.negSucc 156, Int.ofNat 60, Int.negSucc 153, Int.ofNat 59, Int.negSucc 139, Int.ofNat 57, Int.negSucc 101,
    Int.ofNat 52, Int.negSucc 34, Int.ofNat 43, Int.ofNat 48, Int.ofNat 22, Int.ofNat 97, Int.negSucc 18, Int.ofNat 56,
    Int.negSucc 64, Int.negSucc 38, Int.negSucc 49, Int.negSucc 43, Int.ofNat 42, Int.ofNat 56, Int.ofNat 43, Int.ofNat 4,
    Int.negSucc 66, Int.negSucc 82, Int.ofNat 70, Int.ofNat 89, Int.negSucc 64, Int.negSucc 47, Int.ofNat 41, Int.ofNat 13,
    Int.negSucc 17, Int.negSucc 1, Int.ofNat 5, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9, Int.negSucc 18, Int.ofNat 13, Int.negSucc 13, Int.negSucc 2, Int.negSucc 4, Int.negSucc 27, Int.ofNat 8,
    Int.negSucc 54, Int.ofNat 21, Int.negSucc 66, Int.ofNat 32, Int.negSucc 48, Int.ofNat 35, Int.negSucc 3, Int.ofNat 25,
    Int.ofNat 31, Int.negSucc 4, Int.ofNat 11, Int.negSucc 31, Int.negSucc 22, Int.negSucc 9, Int.ofNat 15, Int.ofNat 21,
    Int.ofNat 27, Int.negSucc 19, Int.negSucc 54, Int.ofNat 28, Int.ofNat 39, Int.negSucc 26, Int.negSucc 14, Int.ofNat 14,
    Int.ofNat 2, Int.negSucc 5, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 4, Int.ofNat 16, Int.negSucc 7, Int.ofNat 15, Int.negSucc 5, Int.ofNat 12, Int.negSucc 1, Int.ofNat 7,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 5, Int.negSucc 8, Int.ofNat 4, Int.negSucc 13, Int.ofNat 2, Int.negSucc 8,
    Int.ofNat 1, Int.ofNat 4, Int.ofNat 2, Int.ofNat 8, Int.negSucc 0, Int.negSucc 3, Int.negSucc 5, Int.negSucc 3,
    Int.ofNat 2, Int.ofNat 9, Int.ofNat 1, Int.negSucc 11, Int.ofNat 0, Int.ofNat 7, Int.negSucc 1, Int.negSucc 3,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 4, Int.negSucc 1, Int.ofNat 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 4, Int.negSucc 0, Int.negSucc 3, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LHA_l3d_c2_snd_p6 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

def cd_LHA_l3d_c2_snd_M : List (List Int) := cd_LHA_l3d_c2_snd_p0 ++ cd_LHA_l3d_c2_snd_p1 ++ cd_LHA_l3d_c2_snd_p2 ++ cd_LHA_l3d_c2_snd_p3 ++ cd_LHA_l3d_c2_snd_p4 ++ cd_LHA_l3d_c2_snd_p5 ++ cd_LHA_l3d_c2_snd_p6
def cd_LHA_l3d_c2_snd : List (List Int) × Nat := (cd_LHA_l3d_c2_snd_M, 2517099)

def cd_LHA_l3d_c2 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LHA_l3d_c2_fst, cd_LHA_l3d_c2_snd)
theorem cert_cd_LHA_l3d_c2 :
    bTube2DPairEq (fBuildCdChunk false false 8 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      cd_LHA_l3d_c2 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

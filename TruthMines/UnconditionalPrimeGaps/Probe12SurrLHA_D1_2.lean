import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_D1_1

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_btenc2_p0 : List (List Int) := [
  [
    Int.negSucc 788934901630041, Int.ofNat 162861384631654, Int.ofNat 1361901978387485, Int.negSucc 70757647253475, Int.negSucc 1402786089750262, Int.ofNat 9704014139986, Int.ofNat 1467252863936430, Int.ofNat 147005983515312,
    Int.negSucc 1488795068200183, Int.negSucc 328810812273388, Int.ofNat 1492789247835439, Int.ofNat 706244972349830, Int.negSucc 1586988658549685, Int.negSucc 547406675953651, Int.ofNat 437870750290893, Int.ofNat 2578391128776338,
    Int.negSucc 2096927199434637, Int.negSucc 2158989766524105, Int.ofNat 2680915612387565, Int.ofNat 1081431926460200, Int.negSucc 2171836022630298, Int.negSucc 491802679341849, Int.ofNat 1523094559342865, Int.ofNat 273980953948447,
    Int.negSucc 984835321788802, Int.negSucc 187930314116935, Int.ofNat 573515297475499, Int.ofNat 119764739970804, Int.negSucc 284039977656754, Int.negSucc 70186716606481, Int.ofNat 114973667040161, Int.ofNat 46562406028756,
    Int.negSucc 41391755762654, Int.negSucc 35419679943860, Int.ofNat 21564163746452, Int.ofNat 24137398654915, Int.negSucc 22197006078717, Int.negSucc 5398387832301, Int.ofNat 16644989022175, Int.negSucc 9288239903838,
    Int.negSucc 212477794620, Int.ofNat 3830380766664, Int.negSucc 3204679783607, Int.ofNat 1657766326194, Int.negSucc 635451648832, Int.ofNat 192282179511, Int.negSucc 47352806593, Int.ofNat 9653816237,
    Int.negSucc 1646031720, Int.ofNat 236189308, Int.negSucc 28609655, Int.ofNat 2922239, Int.negSucc 248987, Int.ofNat 16983, Int.negSucc 773, Int.negSucc 9,
    Int.ofNat 8, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1450834533793088, Int.negSucc 301599591473262, Int.negSucc 2505744820921226, Int.ofNat 133311400484159, Int.ofNat 2579619595315591, Int.negSucc 24972522777672, Int.negSucc 2700282773018749, Int.negSucc 262489685413459,
    Int.ofNat 2740024176049640, Int.ofNat 593954164190709, Int.negSucc 2750490623693293, Int.negSucc 1288123098487417, Int.ofNat 2929871028428204, Int.ofNat 989366089483907, Int.negSucc 798443670552491, Int.negSucc 4766276074284257,
    Int.ofNat 3910740654719527, Int.ofNat 3956420806582537, Int.negSucc 4983104454423985, Int.negSucc 1957823615014348, Int.ofNat 4031305408426035, Int.ofNat 871625957589042, Int.negSucc 2827350097305074, Int.negSucc 476062943167292,
    Int.ofNat 1831335367789099, Int.ofNat 326031357680905, Int.negSucc 1069793412242327, Int.negSucc 208760535387690, Int.ofNat 532766787257410, Int.ofNat 123028895096029, Int.negSucc 218170934735515, Int.negSucc 82104630168491,
    Int.ofNat 80063222143271, Int.ofNat 62500687114689, Int.negSucc 41417483983066, Int.negSucc 42253088725971, Int.ofNat 40828836116329, Int.ofNat 8806506328463, Int.negSucc 29868013303423, Int.ofNat 17009464939616,
    Int.ofNat 170686487558, Int.negSucc 6841275413524, Int.ofNat 5786188348927, Int.negSucc 3007564954111, Int.ofNat 1156341628623, Int.negSucc 350665123619, Int.ofNat 86504751205, Int.negSucc 17660390081,
    Int.ofNat 3014804719, Int.negSucc 433060910, Int.ofNat 52511021, Int.negSucc 5369341, Int.ofNat 458052, Int.negSucc 31291, Int.ofNat 1428, Int.ofNat 17,
    Int.negSucc 14, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1120870057477850, Int.ofNat 238937818634362, Int.ofNat 1939351144536895, Int.negSucc 111994624376656, Int.negSucc 1992729818647201, Int.ofNat 39386653202755, Int.ofNat 2091872937340227, Int.ofNat 180629955261622,
    Int.negSucc 2122957843638405, Int.negSucc 428672239559160, Int.ofNat 2139759342350878, Int.ofNat 965114190296599, Int.negSucc 2295725099711908, Int.negSucc 715492812929771, Int.ofNat 597428825521639, Int.ofNat 3752139049344020,
    Int.negSucc 3175342796285021, Int.negSucc 3016979175102243, Int.ofNat 3999209108421059, Int.ofNat 1424725960995363, Int.negSucc 3219500317456050, Int.negSucc 580307080248107, Int.ofNat 2258259370186465, Int.ofNat 288904342007939,
    Int.negSucc 1471349429785138, Int.negSucc 196159001213823, Int.ofNat 868611319758349, Int.ofNat 128404932544776, Int.negSucc 440572020226387, Int.negSucc 77676676583373, Int.ofNat 187207098662935, Int.ofNat 53359259369927,
    Int.negSucc 72741813352728, Int.negSucc 40849624992866, Int.ofNat 36838731337368, Int.ofNat 26675343509800, Int.negSucc 31535283949469, Int.negSucc 3686293610601, Int.ofNat 20999557010970, Int.negSucc 12935320534319,
    Int.ofNat 479947954602, Int.ofNat 4719578583617, Int.negSucc 4170720616793, Int.ofNat 2208759611512, Int.negSucc 859092878883, Int.ofNat 262688612866, Int.negSucc 65218278336, Int.ofNat 13384267764,
    Int.negSucc 2295003345, Int.ofNat 330981032, Int.negSucc 40286511, Int.ofNat 4135673, Int.negSucc 354391, Int.ofNat 24344, Int.negSucc 1119, Int.negSucc 13,
    Int.ofNat 11, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 713859708939090, Int.negSucc 161551305709322, Int.negSucc 1240653300970735, Int.ofNat 85550599064185, Int.ofNat 1268819784430557, Int.negSucc 56770521965560, Int.negSucc 1341224258950125, Int.negSucc 80017647429647,
    Int.ofNat 1361702700127429, Int.ofNat 225481584250569, Int.negSucc 1385901229321052, Int.negSucc 567176809398597, Int.ofNat 1512770472877368, Int.ofNat 378410426951528, Int.negSucc 349055609791132, Int.negSucc 2500721604449424,
    Int.ofNat 2265972717644302, Int.ofNat 1857811845116355, Int.negSucc 2782955226706599, Int.negSucc 766876807144542, Int.ofNat 2215348789421040, Int.ofNat 220933749295046, Int.negSucc 1553303114168293, Int.negSucc 57967442663671,
    Int.ofNat 1024575953871315, Int.ofNat 35447737339029, Int.negSucc 618234210225237, Int.negSucc 28475770713603, Int.ofNat 325082491203622, Int.ofNat 21095994423703, Int.negSucc 147664060669288, Int.negSucc 17684804641947,
    Int.ofNat 62814958814774, Int.ofNat 14267776700182, Int.negSucc 30729275905197, Int.negSucc 7727054449949, Int.ofNat 19974222457784, Int.negSucc 2441928063474, Int.negSucc 10147056810719, Int.ofNat 7901154060093,
    Int.negSucc 1245310344054, Int.negSucc 2130377198978, Int.ofNat 2191480339113, Int.negSucc 1228296585973, Int.ofNat 493838437848, Int.negSucc 154500873821, Int.ofNat 39026655921, Int.negSucc 8120485599,
    Int.ofNat 1408646375, Int.negSucc 205246396, Int.ofNat 25225819, Int.negSucc 2615470, Int.ofNat 226622, Int.negSucc 15777, Int.ofNat 738, Int.ofNat 8,
    Int.negSucc 8, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 364808570746707, Int.ofNat 94753772155653, Int.ofNat 641204113794629, Int.negSucc 62199142384515, Int.negSucc 648034657557123, Int.ofNat 70075679105502, Int.ofNat 696904746389761, Int.negSucc 4626449203300,
    Int.negSucc 708390746815832, Int.negSucc 53791430404278, Int.ofNat 737811817088670, Int.ofNat 228133498893359, Int.negSucc 838563989153728, Int.negSucc 92845295164989, Int.ofNat 136208286038724, Int.ofNat 1423474446892776,
    Int.negSucc 1475139796551387, Int.negSucc 864896017202887, Int.ofNat 1728543695679737, Int.ofNat 206253257874330, Int.negSucc 1344579942662462, Int.ofNat 83077439756671, Int.ofNat 940207474307450, Int.negSucc 136633399353960,
    Int.negSucc 634132880369779, Int.ofNat 100744942679130, Int.ofNat 397771013077901, Int.negSucc 57153352485608, Int.negSucc 221675600454352, Int.ofNat 27769374727326, Int.ofNat 110569366620467, Int.negSucc 12846177523531,
    Int.negSucc 52248388826706, Int.ofNat 7982262930697, Int.ofNat 24462887987341, Int.negSucc 7789099604421, Int.negSucc 9887728792635, Int.ofNat 7228483604883, Int.ofNat 1085045010449, Int.negSucc 3577626881038,
    Int.ofNat 1808881562046, Int.negSucc 15721596470, Int.negSucc 531118990589, Int.ofNat 401140431009, Int.negSucc 184594377844, Int.ofNat 62669490100, Int.negSucc 16751524641, Int.ofNat 3636871719,
    Int.negSucc 652696507, Int.ofNat 97893544, Int.negSucc 12354206, Int.ofNat 1314952, Int.negSucc 117192, Int.ofNat 8426, Int.negSucc 410, Int.negSucc 5,
    Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 153719284803091, Int.negSucc 53167868862182, Int.negSucc 277998491840621, Int.ofNat 46236251773623, Int.ofNat 272685452748232, Int.negSucc 73890601134833, Int.negSucc 305907435065743, Int.ofNat 51311517178163,
    Int.ofNat 312047840455207, Int.negSucc 43468151532039, Int.negSucc 342225938358933, Int.negSucc 29198843317147, Int.ofNat 423821938427547, Int.negSucc 70060838657915, Int.negSucc 9732591141521, Int.negSucc 759318480670030,
    Int.ofNat 966182142442578, Int.ofNat 270173264762551, Int.negSucc 1060188955680850, Int.ofNat 118858157072777, Int.ofNat 794272029419132, Int.negSucc 251641893805707, Int.negSucc 550417070927586, Int.ofNat 241516474441061,
    Int.ofNat 382461367947496, Int.negSucc 175148474909085, Int.negSucc 252473148127948, Int.ofNat 105457068680637, Int.ofNat 150359182972034, Int.negSucc 56013442133247, Int.negSucc 81972023447267, Int.ofNat 30212701587083,
    Int.ofNat 41984611330838, Int.negSucc 19952467293733, Int.negSucc 18790674431027, Int.ofNat 15575429488116, Int.ofNat 3554208271050, Int.negSucc 9170735449106, Int.ofNat 3852501022637, Int.ofNat 975158896482,
    Int.negSucc 1961592160158, Int.ofNat 1155159794299, Int.negSucc 392315967939, Int.ofNat 68851086168, Int.ofNat 6482609240, Int.negSucc 9258803286, Int.ofNat 3697669567, Int.negSucc 993232938,
    Int.ofNat 204672144, Int.negSucc 33980590, Int.ofNat 4658486, Int.negSucc 534012, Int.ofNat 51148, Int.negSucc 3959, Int.ofNat 207, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 78977034742537, Int.ofNat 35905046597649, Int.ofNat 147922953786598, Int.negSucc 36676551132595, Int.negSucc 139902038092532, Int.ofNat 66406783385724, Int.ofNat 164804844140440, Int.negSucc 58265692003396,
    Int.negSucc 169064503681421, Int.ofNat 64391888910241, Int.ofNat 195060190034337, Int.negSucc 28271950766279, Int.negSucc 262561189826404, Int.ofNat 106789735987165, Int.negSucc 28518144080056, Int.ofNat 495607944639409,
    Int.negSucc 720089585726917, Int.negSucc 74228165518477, Int.ofNat 758707509373912, Int.negSucc 200293624452970, Int.negSucc 551579762940114, Int.ofNat 275129587009273, Int.ofNat 376197664508640, Int.negSucc 248184233103581,
    Int.negSucc 264599117546682, Int.ofNat 181181011031067, Int.ofNat 179222753618785, Int.negSucc 111952166122745, Int.negSucc 109523600808635, Int.ofNat 61039021309852, Int.ofNat 61229472396953, Int.negSucc 33121635268669,
    Int.negSucc 31825243800761, Int.ofNat 21040852342802, Int.ofNat 13690537749403, Int.negSucc 15340402440009, Int.negSucc 1047107716881, Int.ofNat 8158917862773, Int.negSucc 4572758652931, Int.negSucc 108338243475,
    Int.ofNat 1680502986489, Int.negSucc 1266257330693, Int.ofNat 568120946929, Int.negSucc 178102454027, Int.ofNat 39656973457, Int.negSucc 5604625732, Int.ofNat 130257067, Int.ofNat 185759956,
    Int.negSucc 63179758, Int.ofNat 13204583, Int.negSucc 2089143, Int.ofNat 266156, Int.negSucc 27798, Int.ofNat 2316, Int.negSucc 127, Int.negSucc 2,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 78332899051150, Int.negSucc 30942882807675, Int.negSucc 144002620274342, Int.ofNat 29208338828798, Int.ofNat 138950347482916, Int.negSucc 49793301625706, Int.negSucc 158764849810516, Int.ofNat 40204370909230,
    Int.ofNat 162838146376916, Int.negSucc 39479142657086, Int.negSucc 181066784912232, Int.ofNat 4232711466383, Int.ofNat 234432857719877, Int.negSucc 67310244495921, Int.ofNat 14629679346562, Int.negSucc 437662545720796,
    Int.ofNat 592655977604124, Int.ofNat 102776233308441, Int.negSucc 633866863392702, Int.ofNat 132971778935825, Int.ofNat 461640815548386, Int.negSucc 202920618087947, Int.negSucc 310634162269265, Int.ofNat 187132165721903,
    Int.ofNat 213702359246956, Int.negSucc 139195811897611, Int.negSucc 141156017354324, Int.ofNat 88522576490805, Int.ofNat 82915404238957, Int.negSucc 49324695501172, Int.negSucc 43579111341655, Int.ofNat 26038599179981,
    Int.ofNat 21197564536871, Int.negSucc 15089580034545, Int.negSucc 8762337145214, Int.ofNat 10101092339864, Int.ofNat 772926148514, Int.negSucc 5278816626149, Int.ofNat 2766302827816, Int.ofNat 235101372075,
    Int.negSucc 1112536069726, Int.ofNat 761046859509, Int.negSucc 305106419770, Int.ofNat 78392562330, Int.negSucc 10142910409, Int.negSucc 1432806456, Int.ofNat 1241876744, Int.negSucc 405621168,
    Int.ofNat 91992390, Int.negSucc 16227741, Int.ofNat 2327181, Int.negSucc 276921, Int.ofNat 27395, Int.negSucc 2172, Int.ofNat 112, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc2_p1 : List (List Int) := [
  [
    Int.negSucc 77949505593951, Int.ofNat 24734021163374, Int.ofNat 139763326748145, Int.negSucc 19806500043056, Int.negSucc 138469300375658, Int.ofNat 28988191944821, Int.ofNat 152192527644561, Int.negSucc 17260378731419,
    Int.negSucc 155789905379010, Int.ofNat 8393854677783, Int.ofNat 165100419925424, Int.ofNat 26582472407178, Int.negSucc 200387653636039, Int.ofNat 16838351147794, Int.ofNat 5647622792103, Int.ofNat 363541674209047,
    Int.negSucc 431634122479437, Int.negSucc 143449458063049, Int.ofNat 477850281214198, Int.negSucc 41491920953694, Int.negSucc 352478143324804, Int.ofNat 106049350448719, Int.ofNat 234311756133513, Int.negSucc 105102912469973,
    Int.negSucc 155755021521869, Int.ofNat 81154311096823, Int.ofNat 98292934564369, Int.negSucc 54252370768455, Int.negSucc 53629051511929, Int.ofNat 31323045381425, Int.ofNat 24748136434487, Int.negSucc 15729208353921,
    Int.negSucc 10158863010061, Int.ofNat 7524330749382, Int.ofNat 3819609057991, Int.negSucc 4014518302622, Int.negSucc 769763441092, Int.ofNat 2087179261043, Int.negSucc 645544313531, Int.negSucc 442041921955,
    Int.ofNat 484658291962, Int.negSucc 181785795203, Int.negSucc 1098562495, Int.ofNat 38787835482, Int.negSucc 24765776578, Int.ofNat 9792475338, Int.negSucc 2875675361, Int.ofNat 667429002,
    Int.negSucc 126185906, Int.ofNat 19779346, Int.negSucc 2599092, Int.ofNat 287785, Int.negSucc 26674, Int.ofNat 1982, Int.negSucc 94, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 36262966204450, Int.negSucc 10494485336787, Int.negSucc 64501509728906, Int.ofNat 7492985813999, Int.ofNat 64495016287823, Int.negSucc 9588545495079, Int.negSucc 69514217675497, Int.ofNat 3930819532685,
    Int.ofNat 71340616559109, Int.ofNat 2353629353918, Int.negSucc 73018934869631, Int.negSucc 17827197375553, Int.ofNat 86600304218801, Int.ofNat 909571441493, Int.negSucc 3321181413179, Int.negSucc 158708695125724,
    Int.ofNat 173458566540564, Int.ofNat 70376667685499, Int.negSucc 194807806335105, Int.ofNat 9621808160890, Int.ofNat 141486561393336, Int.negSucc 38719558108268, Int.negSucc 89348183397341, Int.ofNat 40454181996801,
    Int.ofNat 55921295380970, Int.negSucc 33824068472184, Int.negSucc 33064720630900, Int.ofNat 25340485206102, Int.ofNat 15383089464034, Int.negSucc 15890949211117, Int.negSucc 4302677547969, Int.ofNat 7615860742976,
    Int.negSucc 152697679027, Int.negSucc 2428115503148, Int.ofNat 777436826554, Int.ofNat 159967019899, Int.negSucc 120047279819, Int.ofNat 177380739477, Int.negSucc 282005947475, Int.ofNat 179634886006,
    Int.ofNat 4231572465, Int.negSucc 96936714917, Int.ofNat 90334323910, Int.negSucc 51129914144, Int.ofNat 21159488091, Int.negSucc 6841189841, Int.ofNat 1785816749, Int.negSucc 383639136,
    Int.ofNat 68664523, Int.negSucc 10326461, Int.ofNat 1312217, Int.negSucc 141042, Int.ofNat 12681, Int.negSucc 904, Int.ofNat 38, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 41573511565147, Int.negSucc 9466931601054, Int.negSucc 72160605454425, Int.ofNat 5370228934106, Int.ofNat 73835895551094, Int.negSucc 4193544802675, Int.negSucc 78586050355644, Int.negSucc 3926843773559,
    Int.ofNat 79508062208675, Int.ofNat 11231220315717, Int.negSucc 82623846922445, Int.negSucc 32202387311986, Int.ofNat 90033210832858, Int.ofNat 20845351961801, Int.negSucc 23665632472838, Int.negSucc 144527740836546,
    Int.ofNat 135443871433458, Int.ofNat 111859993985677, Int.negSucc 166567747341660, Int.negSucc 50728003501898, Int.ofNat 136354491246031, Int.ofNat 19001235222697, Int.negSucc 100827620778065, Int.negSucc 9443322787584,
    Int.ofNat 69595286286665, Int.ofNat 9207981078677, Int.negSucc 43752620796385, Int.negSucc 9321908613457, Int.ofNat 25411055759022, Int.ofNat 7143938060059, Int.negSucc 14279886894118, Int.negSucc 3858896920049,
    Int.ofNat 7965686340000, Int.ofNat 1093719631248, Int.negSucc 4273762680248, Int.ofNat 558552225671, Int.ofNat 1849749559635, Int.negSucc 1040780064393, Int.negSucc 252452366687, Int.ofNat 546157605801,
    Int.negSucc 255633507430, Int.ofNat 1226914956, Int.ofNat 70191575014, Int.negSucc 51423069780, Int.ofNat 23094724829, Int.negSucc 7678458230, Int.ofNat 2014677424, Int.negSucc 430017878,
    Int.ofNat 75934123, Int.negSucc 11206388, Int.ofNat 1390525, Int.negSucc 145346, Int.ofNat 12724, Int.negSucc 908, Int.ofNat 47, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 120341968401978, Int.ofNat 27485228209958, Int.ofNat 209193365197918, Int.negSucc 15035010123915, Int.negSucc 213894001713545, Int.ofNat 10713972292302, Int.ofNat 226372232856344, Int.ofNat 12147021201994,
    Int.negSucc 229904440725196, Int.negSucc 36145329933473, Int.ofNat 234674903284192, Int.ofNat 93952850263743, Int.negSucc 256898597871480, Int.negSucc 60980253084083, Int.ofNat 58256908571424, Int.ofNat 425384585431300,
    Int.negSucc 390901262084733, Int.negSucc 311164967043494, Int.ofNat 477072666066147, Int.ofNat 125124640580139, Int.negSucc 378963962044220, Int.negSucc 33604764361600, Int.ofNat 266286696443919, Int.ofNat 7256428839474,
    Int.negSucc 176094087355402, Int.negSucc 4903146911160, Int.ofNat 106316920144467, Int.ofNat 5203896523364, Int.negSucc 56305019875157, Int.negSucc 4584061391067, Int.ofNat 26356857643091, Int.ofNat 3653516277193,
    Int.negSucc 11890361764921, Int.negSucc 2417534141819, Int.ofNat 6010858545548, Int.ofNat 895879645046, Int.negSucc 3586715606569, Int.ofNat 761644113763, Int.ofNat 1555906833974, Int.negSucc 1353670273530,
    Int.ofNat 283062355911, Int.ofNat 304707151641, Int.negSucc 343180323087, Int.ofNat 197542184876, Int.negSucc 80508947049, Int.ofNat 25402407823, Int.negSucc 6454525291, Int.ofNat 1348933531,
    Int.negSucc 234807842, Int.ofNat 34311865, Int.negSucc 4228231, Int.ofNat 439589, Int.negSucc 38221, Int.ofNat 2677, Int.negSucc 127, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 164958926631103, Int.negSucc 36684113648375, Int.negSucc 286239646768836, Int.ofNat 18935870807359, Int.ofNat 293267596489789, Int.negSucc 10905755851994, Int.negSucc 309066360881046, Int.negSucc 20644024619797,
    Int.ofNat 314037342253328, Int.ofNat 55587991509224, Int.negSucc 318076222453145, Int.negSucc 134111739541785, Int.ofNat 345749447004557, Int.ofNat 92129024661534, Int.negSucc 80764885572694, Int.negSucc 572746335536816,
    Int.ofNat 509100459335457, Int.ofNat 430381509033214, Int.negSucc 627169100843031, Int.negSucc 181477320159003, Int.ofNat 497825383710508, Int.ofNat 56926204115099, Int.negSucc 346364876162249, Int.negSucc 18647845783745,
    Int.ofNat 225780342330451, Int.ofNat 11045395085398, Int.negSucc 133814063461534, Int.negSucc 7511985690759, Int.ofNat 68217793981226, Int.ofNat 5343124147752, Int.negSucc 29413514446999, Int.negSucc 4876707244386,
    Int.ofNat 11774921773248, Int.ofNat 4376068189335, Int.negSucc 5880744550146, Int.negSucc 2841850514546, Int.ofNat 4487124147962, Int.ofNat 29578105668, Int.negSucc 2683949853168, Int.ofNat 1834996489184,
    Int.negSucc 173377811091, Int.negSucc 588410541788, Int.ofNat 555178082495, Int.negSucc 302065007632, Int.ofNat 119482433920, Int.negSucc 36985561923, Int.ofNat 9271942039, Int.negSucc 1918280068,
    Int.ofNat 331272589, Int.negSucc 48091517, Int.ofNat 5892142, Int.negSucc 609148, Int.ofNat 52626, Int.negSucc 3651, Int.ofNat 170, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 162530202125385, Int.ofNat 35185201023458, Int.ofNat 281490018156381, Int.negSucc 17133325074076, Int.negSucc 288996574100596, Int.ofNat 7333873094124, Int.ofNat 303488889182634, Int.ofNat 24040227158891,
    Int.negSucc 308393899831420, Int.negSucc 60032619429230, Int.ofNat 310572641260229, Int.ofNat 137117188010617, Int.negSucc 335067938016901, Int.negSucc 98829407485087, Int.ofNat 81852110623938, Int.ofNat 553482113669516,
    Int.negSucc 476277039224129, Int.negSucc 429444808504477, Int.ofNat 593073659971334, Int.ofNat 191286338232641, Int.negSucc 471988404123969, Int.negSucc 69405537480202, Int.ofNat 326969766895869, Int.ofNat 29458384368152,
    Int.negSucc 211035516028489, Int.negSucc 18024886398402, Int.ofNat 123236649689194, Int.ofNat 10789214129822, Int.negSucc 61011416921632, Int.negSucc 6613153057983, Int.ofNat 24626716570202, Int.ofNat 5736487797407,
    Int.negSucc 8826205697631, Int.negSucc 5438225985559, Int.ofNat 4425677295717, Int.ofNat 3995137322716, Int.negSucc 4258163391350, Int.negSucc 741878430337, Int.ofNat 3056757346478, Int.negSucc 1820224077374,
    Int.ofNat 29377582029, Int.ofNat 700002710609, Int.negSucc 608531641262, Int.ofNat 320742619988, Int.negSucc 124544476005, Int.ofNat 38068788898, Int.negSucc 9454499128, Int.ofNat 1941733247,
    Int.negSucc 333306663, Int.ofNat 48135618, Int.negSucc 5869340, Int.ofNat 603871, Int.negSucc 51886, Int.ofNat 3573, Int.negSucc 163, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 125067623847120, Int.negSucc 26271235983902, Int.negSucc 216144677012108, Int.ofNat 11940195751393, Int.ofNat 222416647004443, Int.negSucc 2862633698802, Int.negSucc 232724391591058, Int.negSucc 21543658702402,
    Int.ofNat 236471778293205, Int.ofNat 50422726161075, Int.negSucc 236828318150197, Int.negSucc 109627713882566, Int.ofNat 253335898094716, Int.ofNat 82726621483692, Int.negSucc 65311207663501, Int.negSucc 416604457852345,
    Int.ofNat 345473977306412, Int.ofNat 335471425796656, Int.negSucc 435872815676940, Int.negSucc 158487028585622, Int.ofNat 348418780906192, Int.ofNat 65408889293143, Int.negSucc 240751922174914, Int.negSucc 32768805397806,
    Int.ofNat 153921264793005, Int.ofNat 20761539037810, Int.negSucc 88482250224730, Int.negSucc 12076693192452, Int.ofNat 42481420473054, Int.ofNat 6928020847431, Int.negSucc 15946978735636, Int.negSucc 5534102851237,
    Int.ofNat 4956611447255, Int.ofNat 5166595862537, Int.negSucc 2542342663783, Int.negSucc 3964842067301, Int.ofNat 3219822449242, Int.ofNat 1067216808927, Int.negSucc 2660690188495, Int.ofNat 1421142352374,
    Int.ofNat 75352079318, Int.negSucc 625518564112, Int.ofNat 513497890560, Int.negSucc 263986802927, Int.ofNat 100934771694, Int.negSucc 30514296984, Int.ofNat 7514498885, Int.negSucc 1532800666,
    Int.ofNat 261601147, Int.negSucc 37587866, Int.ofNat 4561203, Int.negSucc 466969, Int.ofNat 39898, Int.negSucc 2728, Int.ofNat 123, Int.ofNat 1,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 76649442847972, Int.ofNat 15450573904800, Int.ofNat 132084541036554, Int.negSucc 6331403393920, Int.negSucc 136333972739342, Int.negSucc 449288542420, Int.ofNat 141999534069935, Int.ofNat 15631649652917,
    Int.negSucc 144256476103499, Int.negSucc 34216063790258, Int.ofNat 143513364453646, Int.ofNat 70480087406986, Int.negSucc 151726838547959, Int.negSucc 56052970565469, Int.ofNat 42137852220110, Int.ofNat 247682730738236,
    Int.negSucc 194856827489547, Int.negSucc 209915616906700, Int.ofNat 250750835738746, Int.ofNat 106713882429813, Int.negSucc 201993782537751, Int.negSucc 50251879502604, Int.ofNat 139400832221805, Int.ofNat 28697851364719,
    Int.negSucc 88093358307521, Int.negSucc 18799406463371, Int.ofNat 49571414428206, Int.ofNat 10975690837026, Int.negSucc 22826631153382, Int.negSucc 6131352816702, Int.ofNat 7703235990696, Int.ofNat 4488992398259,
    Int.negSucc 1828006532055, Int.negSucc 3982617038039, Int.ofNat 1019295172582, Int.ofNat 3088096083925, Int.negSucc 1972257529427, Int.negSucc 998717315854, Int.ofNat 1859349253505, Int.negSucc 893285278762,
    Int.negSucc 113821648857, Int.ofNat 445778322423, Int.negSucc 347720814444, Int.ofNat 174436187573, Int.negSucc 65633266057, Int.ofNat 19606972961, Int.negSucc 4782995272, Int.ofNat 968001740,
    Int.negSucc 164090063, Int.ofNat 23432403, Int.negSucc 2826615, Int.ofNat 287592, Int.negSucc 24398, Int.ofNat 1653, Int.negSucc 73, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc2_p2 : List (List Int) := [
  [
    Int.ofNat 37415182066886, Int.negSucc 7056241734800, Int.negSucc 64183838542272, Int.ofNat 2365979512563, Int.ofNat 66563345587119, Int.ofNat 1834160380514, Int.negSucc 68866189333862, Int.negSucc 9423481805240,
    Int.ofNat 69923238047865, Int.ofNat 19103164376650, Int.negSucc 68921174649491, Int.negSucc 36841915472863, Int.ofNat 71499281689214, Int.ofNat 31333872573368, Int.negSucc 22324556354759, Int.negSucc 115090993761766,
    Int.ofNat 82580078343099, Int.ofNat 105905848344287, Int.negSucc 110296483025292, Int.negSucc 59612923764251, Int.ofNat 90288996739911, Int.ofNat 32483153226123, Int.negSucc 62438030693154, Int.negSucc 20786118833029,
    Int.ofNat 38809032887579, Int.ofNat 14094414743255, Int.negSucc 21092162890277, Int.negSucc 8415148332588, Int.ofNat 9060363261795, Int.ofNat 4691223397921, Int.negSucc 2487557677541, Int.negSucc 3147067448893,
    Int.ofNat 193481074389, Int.ofNat 2566748058947, Int.negSucc 212037242103, Int.negSucc 1952313933530, Int.ofNat 994332950473, Int.ofNat 703252459421, Int.negSucc 1063004551133, Int.ofNat 456841306691,
    Int.ofNat 97612844403, Int.negSucc 258480048817, Int.ofNat 191778482877, Int.negSucc 93683292757, Int.ofNat 34600446062, Int.negSucc 10187813521, Int.ofNat 2455734086, Int.negSucc 491928417,
    Int.ofNat 82629607, Int.negSucc 11699329, Int.ofNat 1399354, Int.negSucc 141090, Int.ofNat 11845, Int.negSucc 792, Int.ofNat 34, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15036358274025, Int.ofNat 2557545693149, Int.ofNat 25624460767747, Int.negSucc 543029579333, Int.negSucc 26755595355853, Int.negSucc 1637780000445, Int.ofNat 27438492958363, Int.ofNat 4801923397341,
    Int.negSucc 27822332590448, Int.negSucc 8993034259658, Int.ofNat 27122210390180, Int.ofNat 16188961794806, Int.negSucc 27328003790612, Int.negSucc 14856787492507, Int.ofNat 10141953038861, Int.ofNat 42809111991128,
    Int.negSucc 26026470584126, Int.negSucc 44739795748787, Int.ofNat 37489562212546, Int.ofNat 28617703214186, Int.negSucc 31798432272499, Int.negSucc 17944314821225, Int.ofNat 22308667487880, Int.ofNat 12543361311902,
    Int.negSucc 13620839537535, Int.negSucc 8815409726292, Int.ofNat 7045305664782, Int.ofNat 5465727273208, Int.negSucc 2741688081614, Int.negSucc 3098937869576, Int.ofNat 517290061054, Int.ofNat 1920184299855,
    Int.ofNat 144410855540, Int.negSucc 1394226241550, Int.ofNat 20617491413, Int.ofNat 998024915367, Int.negSucc 444210491578, Int.negSucc 370804200699, Int.ofNat 502822375043, Int.negSucc 198836596059,
    Int.negSucc 56180656200, Int.ofNat 122423866530, Int.negSucc 87472979738, Int.ofNat 41760845138, Int.negSucc 15154279319, Int.ofNat 4396664205, Int.negSucc 1046186392, Int.ofNat 207135251,
    Int.negSucc 34414687, Int.ofNat 4820966, Int.negSucc 570288, Int.ofNat 56797, Int.negSucc 4700, Int.ofNat 309, Int.negSucc 13, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6233034465954, Int.negSucc 1034430437384, Int.negSucc 10604666384392, Int.ofNat 192122808487, Int.ofNat 11087912691313, Int.ofNat 737876829732, Int.negSucc 11375410815562, Int.negSucc 2076582863446,
    Int.ofNat 11510964763527, Int.ofNat 3787730423792, Int.negSucc 11271055631606, Int.negSucc 6829080108805, Int.ofNat 11265001073306, Int.ofNat 6367638044999, Int.negSucc 4507957149331, Int.negSucc 17272929862416,
    Int.ofNat 10108885757156, Int.ofNat 19006719582469, Int.negSucc 14997213850903, Int.negSucc 12728508866728, Int.ofNat 13079719545407, Int.ofNat 8291336377293, Int.negSucc 9487025106059, Int.negSucc 5946274468386,
    Int.ofNat 5962558549031, Int.ofNat 4329115082083, Int.negSucc 3203982017041, Int.negSucc 2830837102831, Int.ofNat 1403888522827, Int.ofNat 1658586654201, Int.negSucc 457097088129, Int.negSucc 968590140465,
    Int.ofNat 121044369926, Int.ofNat 613195056093, Int.negSucc 111745660255, Int.negSucc 385920353465, Int.ofNat 216614287889, Int.ofNat 122717857969, Int.negSucc 200360112650, Int.ofNat 87346365594,
    Int.ofNat 17021116344, Int.negSucc 47086512954, Int.ofNat 34759049000, Int.negSucc 16829758807, Int.ofNat 6154593977, Int.negSucc 1793793904, Int.ofNat 427981289, Int.negSucc 84855933,
    Int.ofNat 14104658, Int.negSucc 1975040, Int.ofNat 233345, Int.negSucc 23192, Int.ofNat 1914, Int.negSucc 126, Int.ofNat 5, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3732648398604, Int.ofNat 770759599457, Int.ofNat 6442821575469, Int.negSucc 337601869752, Int.negSucc 6633856298278, Int.ofNat 65317619768, Int.ofNat 6961612667262, Int.ofNat 690697249510,
    Int.negSucc 7046449339958, Int.negSucc 1506157612809, Int.ofNat 7129226128416, Int.ofNat 3334636543940, Int.negSucc 7562652026175, Int.negSucc 2592530614694, Int.ofNat 2234339264486, Int.ofNat 12066004236566,
    Int.negSucc 9896694059685, Int.negSucc 10434090628165, Int.ofNat 12754548338831, Int.ofNat 5482478523350, Int.negSucc 10537045401555, Int.negSucc 2659080951745, Int.ofNat 7619709055956, Int.ofNat 1590667450733,
    Int.negSucc 5076321238729, Int.negSucc 1201887860120, Int.ofNat 3063913219264, Int.ofNat 867646090745, Int.negSucc 1638961605327, Int.negSucc 540558544024, Int.ofNat 782639540071, Int.ofNat 307132299857,
    Int.negSucc 360689775119, Int.negSucc 166557071010, Int.ofNat 190198803637, Int.ofNat 74876155549, Int.negSucc 127486861584, Int.ofNat 6173506077, Int.ofNat 66395304204, Int.negSucc 46699761502,
    Int.ofNat 5318182145, Int.ofNat 13764200130, Int.negSucc 13161565026, Int.ofNat 7142499211, Int.negSucc 2808740637, Int.ofNat 863492080, Int.negSucc 214914117, Int.ofNat 44136699,
    Int.negSucc 7564128, Int.ofNat 1089180, Int.negSucc 132233, Int.ofNat 13526, Int.negSucc 1154, Int.ofNat 79, Int.negSucc 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2296714565756, Int.negSucc 585027122321, Int.negSucc 4033912303107, Int.ofNat 365566426667, Int.ofNat 4079066797246, Int.negSucc 395950305551, Int.negSucc 4381029600005, Int.negSucc 28888658574,
    Int.ofNat 4444995136070, Int.ofNat 406503121671, Int.negSucc 4619184133460, Int.negSucc 1508496783031, Int.ofNat 5211915664019, Int.ofNat 710442846942, Int.negSucc 934068645805, Int.negSucc 8751730930703,
    Int.ofNat 8883636254751, Int.ofNat 5601126355419, Int.negSucc 10547466394372, Int.negSucc 1595568614328, Int.ofNat 8294994204088, Int.negSucc 255171833232, Int.negSucc 5844961834336, Int.ofNat 652188520888,
    Int.ofNat 3965902644855, Int.negSucc 484559035640, Int.negSucc 2513042340573, Int.ofNat 278558817132, Int.ofNat 1415154692142, Int.negSucc 149885112831, Int.negSucc 703221958884, Int.ofNat 79528789742,
    Int.ofNat 322760109198, Int.negSucc 49129099001, Int.negSucc 145569347707, Int.ofNat 42836269168, Int.ofNat 60105173712, Int.negSucc 40065735364, Int.negSucc 9906807776, Int.ofNat 22521968550,
    Int.negSucc 10171553399, Int.negSucc 937905232, Int.ofNat 3880919602, Int.negSucc 2729173482, Int.ofNat 1222309588, Int.negSucc 408751349, Int.ofNat 108168001, Int.negSucc 23310129,
    Int.ofNat 4158387, Int.negSucc 620417, Int.ofNat 77900, Int.negSucc 8246, Int.ofNat 730, Int.negSucc 51, Int.ofNat 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 511017938291, Int.ofNat 200513348170, Int.ofNat 943251440373, Int.negSucc 178091075975, Int.negSucc 906183357206, Int.ofNat 307425140914, Int.ofNat 1033580551644, Int.negSucc 239090628335,
    Int.negSucc 1056842205601, Int.ofNat 225148903442, Int.ofNat 1160539733195, Int.negSucc 3329258064, Int.negSucc 1499937329293, Int.ofNat 394366575089, Int.negSucc 98322430595, Int.ofNat 2797844411642,
    Int.negSucc 3723063465371, Int.negSucc 699591928939, Int.ofNat 4030334275056, Int.negSucc 820261781011, Int.negSucc 2945311233822, Int.ofNat 1309316881643, Int.ofNat 1959269572240, Int.negSucc 1233932820902,
    Int.negSucc 1345517683345, Int.ofNat 946985526694, Int.ofNat 904267930071, Int.negSucc 644818565091, Int.negSucc 527826199557, Int.ofNat 393077275563, Int.ofNat 254487212647, Int.negSucc 215341528187,
    Int.negSucc 101261576176, Int.ofNat 111510485838, Int.ofNat 29636969668, Int.negSucc 58382740238, Int.ofNat 4411212017, Int.ofNat 24538071319, Int.negSucc 14810416046, Int.negSucc 265589542,
    Int.ofNat 5116785983, Int.negSucc 3549677369, Int.ofNat 1350311137, Int.negSucc 289114425, Int.ofNat 4114511, Int.ofNat 23592838, Int.negSucc 10823176, Int.ofNat 3081060,
    Int.negSucc 658193, Int.ofNat 112265, Int.negSucc 15741, Int.ofNat 1839, Int.negSucc 178, Int.ofNat 13, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 841435173011, Int.ofNat 146998231840, Int.ofNat 1433697659793, Int.negSucc 42297456401, Int.negSucc 1495791295916, Int.negSucc 63607470154, Int.ofNat 1548925351991, Int.ofNat 243889605372,
    Int.negSucc 1563948065819, Int.negSucc 448445224813, Int.ofNat 1567093705330, Int.ofNat 875476168576, Int.negSucc 1586008249867, Int.negSucc 785967302538, Int.ofNat 636604000006, Int.ofNat 2395443592556,
    Int.negSucc 1592879940871, Int.negSucc 2574342590231, Int.ofNat 2259590532937, Int.ofNat 1708505254732, Int.negSucc 1991363391711, Int.negSucc 1107443185613, Int.ofNat 1517167602323, Int.ofNat 807391549247,
    Int.negSucc 1014688681387, Int.negSucc 631818698412, Int.ofNat 592408012659, Int.ofNat 464037507304, Int.negSucc 316417573195, Int.negSucc 297278784658, Int.ofNat 167155463054, Int.ofNat 164854721710,
    Int.negSucc 93944901543, Int.negSucc 79648149186, Int.ofNat 58783747405, Int.ofNat 30335683138, Int.negSucc 40015722084, Int.ofNat 707819216, Int.ofNat 19608892437, Int.negSucc 12927394904,
    Int.ofNat 1206984028, Int.ofNat 3803749282, Int.negSucc 3479575627, Int.ofNat 1836775048, Int.negSucc 706224893, Int.ofNat 212885233, Int.negSucc 52050293, Int.ofNat 10514143,
    Int.negSucc 1773518, Int.ofNat 251338, Int.negSucc 30004, Int.ofNat 3012, Int.negSucc 252, Int.ofNat 17, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1050325482406, Int.negSucc 242805736641, Int.negSucc 1828510386359, Int.ofNat 133607253823, Int.ofNat 1865840301213, Int.negSucc 104966913722, Int.negSucc 1983446957343, Int.negSucc 98772004046,
    Int.ofNat 2009133728241, Int.ofNat 294519397696, Int.negSucc 2068321581905, Int.negSucc 808259021082, Int.ofNat 2266205624489, Int.ofNat 518076452614, Int.negSucc 539934693060, Int.negSucc 3700678853092,
    Int.ofNat 3451515257512, Int.ofNat 2759542973296, Int.negSucc 4236008040127, Int.negSucc 1152932694903, Int.ofNat 3415914095327, Int.ofNat 333962890450, Int.negSucc 2455353639974, Int.negSucc 94572860639,
    Int.ofNat 1664419151970, Int.ofNat 84704373346, Int.negSucc 1038499900536, Int.negSucc 89239616603, Int.ofNat 581245888153, Int.ofNat 66881439449, Int.negSucc 295111513798, Int.negSucc 37448638534,
    Int.ofNat 143377570924, Int.ofNat 13413356803, Int.negSucc 71106056112, Int.ofNat 3793927883, Int.ofNat 34749833827, Int.negSucc 14098838268, Int.negSucc 10049416671, Int.ofNat 12097983672,
    Int.negSucc 3907531611, Int.negSucc 1575305499, Int.ofNat 2473570215, Int.negSucc 1535533016, Int.ofNat 648272276, Int.negSucc 208803027, Int.ofNat 53770176, Int.negSucc 11341536,
    Int.ofNat 1987187, Int.negSucc 291754, Int.ofNat 36074, Int.negSucc 3759, Int.ofNat 327, Int.negSucc 23, Int.ofNat 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc2_p3 : List (List Int) := [
  [
    Int.negSucc 412915011247, Int.ofNat 121928264071, Int.ofNat 736524615793, Int.negSucc 87897320894, Int.negSucc 732766528575, Int.ofNat 123463909528, Int.ofNat 802960211678, Int.negSucc 51733870892,
    Int.negSucc 815056625151, Int.ofNat 2986141661, Int.ofNat 865083813880, Int.ofNat 191837231090, Int.negSucc 1019648379737, Int.ofNat 120545398, Int.ofNat 106065586663, Int.ofNat 1762044224542,
    Int.negSucc 1999968696417, Int.negSucc 894748940149, Int.ofNat 2294699024760, Int.ofNat 36329662116, Int.negSucc 1767443340254, Int.ofNat 320612359443, Int.ofNat 1232208177985, Int.negSucc 358212393434,
    Int.negSucc 849541247224, Int.ofNat 269429193427, Int.ofNat 558387565747, Int.negSucc 174591671409, Int.negSucc 325637574695, Int.ofNat 105080960542, Int.ofNat 164334337413, Int.negSucc 59863617028,
    Int.negSucc 73414799857, Int.ofNat 34312172674, Int.ofNat 29202750603, Int.negSucc 21530465491, Int.negSucc 7241741603, Int.ofNat 12277006319, Int.negSucc 2876994757, Int.negSucc 2986359756,
    Int.ofNat 2761133039, Int.negSucc 909562325, Int.negSucc 84726044, Int.ofNat 246761018, Int.negSucc 145313788, Int.ofNat 55383701, Int.negSucc 15877078, Int.ofNat 3617166,
    Int.negSucc 673065, Int.ofNat 103937, Int.negSucc 13451, Int.ofNat 1465, Int.negSucc 133, Int.ofNat 9, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 247529162528, Int.ofNat 33149103576, Int.ofNat 414606440377, Int.ofNat 151389972, Int.negSucc 440484551564, Int.negSucc 49669626494, Int.ofNat 445991523731, Int.ofNat 104703891659,
    Int.negSucc 450749724735, Int.negSucc 176966817032, Int.ofNat 439822991259, Int.ofNat 304123641734, Int.negSucc 417175216527, Int.negSucc 305453440590, Int.ofNat 220935910597, Int.ofNat 597818170968,
    Int.negSucc 235259340360, Int.negSucc 817661414755, Int.ofNat 428602783173, Int.ofNat 641899184297, Int.negSucc 416161678979, Int.negSucc 483249227292, Int.ofNat 330467953394, Int.ofNat 377565411401,
    Int.negSucc 208402128031, Int.negSucc 291764581940, Int.ofNat 101620550226, Int.ofNat 209755359987, Int.negSucc 43116591376, Int.negSucc 135181744793, Int.ofNat 22250271848, Int.ofNat 77536130418,
    Int.negSucc 16896087310, Int.negSucc 39987057983, Int.ofNat 15316469247, Int.ofNat 17771831931, Int.negSucc 14098387981, Int.negSucc 2927064836, Int.ofNat 8670443690, Int.negSucc 4477566856,
    Int.negSucc 208775565, Int.ofNat 1777382589, Int.negSucc 1398448229, Int.ofNat 689544817, Int.negSucc 253327525, Int.ofNat 73727428, Int.negSucc 17508093, Int.ofNat 3447952,
    Int.negSucc 568350, Int.ofNat 78798, Int.negSucc 9200, Int.ofNat 902, Int.negSucc 73, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 415579031049, Int.negSucc 89800134740, Int.negSucc 718973199683, Int.ofNat 45206689831, Int.ofNat 738458413252, Int.negSucc 22922193673, Int.negSucc 779308866613, Int.negSucc 59273102341,
    Int.ofNat 789257406746, Int.ofNat 142977437794, Int.negSucc 807135581641, Int.negSucc 348417815729, Int.ofNat 867609074666, Int.ofNat 250899242090, Int.negSucc 238972419736, Int.negSucc 1394635600931,
    Int.ofNat 1220945196076, Int.ofNat 1135049010488, Int.negSucc 1531790918251, Int.negSucc 552294460502, Int.ofNat 1253462230558, Int.ofNat 238969580645, Int.negSucc 910982877805, Int.negSucc 132641567946,
    Int.ofNat 613996200368, Int.ofNat 108185159232, Int.negSucc 375145765907, Int.negSucc 89582981375, Int.ofNat 206848021164, Int.ofNat 62406995521, Int.negSucc 106634357569, Int.negSucc 35637545657,
    Int.ofNat 54774568581, Int.ofNat 15712425962, Int.negSucc 29505973134, Int.negSucc 2893055652, Int.ofNat 15884151306, Int.negSucc 4561459294, Int.negSucc 5424929737, Int.ofNat 5292066973,
    Int.negSucc 1383007338, Int.negSucc 904314264, Int.ofNat 1153026004, Int.negSucc 679793128, Int.ofNat 279050441, Int.negSucc 88169155, Int.ofNat 22375040, Int.negSucc 4663604,
    Int.ofNat 808814, Int.negSucc 117652, Int.ofNat 14418, Int.negSucc 1489, Int.ofNat 128, Int.negSucc 8, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 175560186025, Int.ofNat 48843948613, Int.ofNat 311018557408, Int.negSucc 33684238831, Int.negSucc 311539506271, Int.ofNat 44114431551, Int.ofNat 339456458034, Int.negSucc 12284720459,
    Int.negSucc 343858210335, Int.negSucc 9946827250, Int.ofNat 364573950403, Int.ofNat 95234718088, Int.negSucc 421264484111, Int.negSucc 22422052906, Int.ofNat 62885010026, Int.ofNat 710667796290,
    Int.negSucc 778909029033, Int.negSucc 409073214520, Int.ofNat 908199702592, Int.ofNat 74702800358, Int.negSucc 713194416147, Int.ofNat 73496935428, Int.ofNat 508900334613, Int.negSucc 96655539143,
    Int.negSucc 354128618835, Int.ofNat 68341023358, Int.ofNat 232545314849, Int.negSucc 38468343371, Int.negSucc 137689952876, Int.ofNat 20961637897, Int.ofNat 73133930421, Int.negSucc 12957717309,
    Int.negSucc 35693297859, Int.ofNat 9805859135, Int.ofNat 15880383525, Int.negSucc 8364158015, Int.negSucc 4786328527, Int.ofNat 5745699006, Int.negSucc 933020848, Int.negSucc 1593997582,
    Int.ofNat 1295909934, Int.negSucc 391029387, Int.negSucc 55552247, Int.ofNat 117062168, Int.negSucc 66237617, Int.ofNat 24719448, Int.negSucc 6982825, Int.ofNat 1572398,
    Int.negSucc 289664, Int.ofNat 44319, Int.negSucc 5684, Int.ofNat 613, Int.negSucc 55, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 97056447804, Int.ofNat 12060070434, Int.ofNat 161878168811, Int.ofNat 1192417497, Int.negSucc 172850088214, Int.negSucc 22759867129, Int.ofNat 173417899311, Int.ofNat 44041569462,
    Int.negSucc 175847333499, Int.negSucc 74715143284, Int.ofNat 168749211317, Int.ofNat 123555694592, Int.negSucc 157674697332, Int.negSucc 126182019475, Int.ofNat 85071767395, Int.ofNat 228866499344,
    Int.negSucc 72587869741, Int.negSucc 319564952434, Int.ofNat 144976257651, Int.ofNat 253582935863, Int.negSucc 140356325963, Int.negSucc 194397833709, Int.ofNat 107373961522, Int.ofNat 152716272060,
    Int.negSucc 61636175845, Int.negSucc 115607512145, Int.ofNat 23002651950, Int.ofNat 81029526677, Int.negSucc 3764567834, Int.negSucc 52136496782, Int.negSucc 442567984, Int.ofNat 31061167776,
    Int.negSucc 1198624525, Int.negSucc 17394159305, Int.ofNat 3535952875, Int.ofNat 8864962491, Int.negSucc 5188945687, Int.negSucc 2263039434, Int.ofNat 3998005531, Int.negSucc 1751672818,
    Int.negSucc 296775709, Int.ofNat 870927255, Int.negSucc 635107626, Int.ofNat 302465040, Int.negSucc 108717618, Int.ofNat 31148309, Int.negSucc 7308302, Int.ofNat 1425498,
    Int.negSucc 233133, Int.ofNat 32110, Int.negSucc 3727, Int.ofNat 363, Int.negSucc 29, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 162381155389, Int.negSucc 33857023029, Int.negSucc 279943177338, Int.ofNat 16378409734, Int.ofNat 288619128607, Int.negSucc 5422156399, Int.negSucc 303260898038, Int.negSucc 26740940703,
    Int.ofNat 307345101644, Int.ofNat 60929733379, Int.negSucc 312940280632, Int.negSucc 141405972298, Int.ofNat 333305599786, Int.ofNat 106224895045, Int.negSucc 96949918140, Int.negSucc 533533442659,
    Int.ofNat 451460249255, Int.ofNat 449394135643, Int.negSucc 571225125512, Int.negSucc 230492222212, Int.ofNat 469022276051, Int.ofNat 111279194134, Int.negSucc 341296922298, Int.negSucc 68389195285,
    Int.ofNat 228009627532, Int.ofNat 55107018560, Int.negSucc 136375150930, Int.negSucc 44494443101, Int.ofNat 73608709556, Int.ofNat 31181732061, Int.negSucc 37985402736, Int.negSucc 18284943807,
    Int.ofNat 20242069649, Int.ofNat 8532435929, Int.negSucc 11567363682, Int.negSucc 2225556123, Int.ofNat 6629577229, Int.negSucc 1492782751, Int.negSucc 2457814035, Int.ofNat 2171026103,
    Int.negSucc 494388418, Int.negSucc 420273244, Int.ofNat 490562605, Int.negSucc 281929907, Int.ofNat 114087640, Int.negSucc 35694444, Int.ofNat 8990974, Int.negSucc 1862752,
    Int.ofNat 321425, Int.negSucc 46546, Int.ofNat 5680, Int.negSucc 584, Int.ofNat 50, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 58687656163, Int.ofNat 16516118574, Int.ofNat 103962478189, Int.negSucc 11818870279, Int.negSucc 104112777285, Int.ofNat 15886004090, Int.ofNat 113883455014, Int.negSucc 5282181881,
    Int.negSucc 115262663672, Int.negSucc 1250150197, Int.ofNat 123449834145, Int.ofNat 30408943784, Int.negSucc 142929464972, Int.negSucc 5194983357, Int.ofNat 22305731902, Int.ofNat 239332510480,
    Int.negSucc 267512548041, Int.negSucc 137349273102, Int.ofNat 310705547624, Int.ofNat 25443745003, Int.negSucc 245473391137, Int.ofNat 23814758873, Int.ofNat 178002447532, Int.negSucc 30933729643,
    Int.negSucc 125405770358, Int.ofNat 20062754652, Int.ofNat 82928234904, Int.negSucc 8934748194, Int.negSucc 50209716459, Int.ofNat 3564161844, Int.ofNat 28161439740, Int.negSucc 2597283038,
    Int.negSucc 14834575279, Int.ofNat 3171976645, Int.ofNat 7018692842, Int.negSucc 3544671058, Int.negSucc 2061363003, Int.ofNat 2571478240, Int.negSucc 573067894, Int.negSucc 586693706,
    Int.ofNat 566671060, Int.negSucc 225007931, Int.ofNat 25519854, Int.ofNat 23477246, Int.negSucc 17692429, Int.ofNat 7223547, Int.negSucc 2131480, Int.ofNat 492332,
    Int.negSucc 92205, Int.ofNat 14271, Int.negSucc 1846, Int.ofNat 200, Int.negSucc 18, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 48747612003, Int.ofNat 6983147772, Int.ofNat 81964188311, Int.negSucc 541401368, Int.negSucc 86808455743, Int.negSucc 8785335856, Int.ofNat 87769616101, Int.ofNat 19119359711,
    Int.negSucc 89155057882, Int.negSucc 33906633246, Int.ofNat 85979292271, Int.ofNat 57826253783, Int.negSucc 83155809573, Int.negSucc 56474190108, Int.ofNat 37812860631, Int.ofNat 126329277309,
    Int.negSucc 58335024273, Int.negSucc 152460636725, Int.ofNat 93832719287, Int.ofNat 110402185954, Int.negSucc 83213188168, Int.negSucc 79429234277, Int.ofNat 60000470446, Int.ofNat 60553963719,
    Int.negSucc 34603873898, Int.negSucc 44877569740, Int.ofNat 14303426240, Int.ofNat 30676224146, Int.negSucc 3176479526, Int.negSucc 19552169148, Int.negSucc 395968731, Int.ofNat 12017133872,
    Int.ofNat 217986752, Int.negSucc 7244835161, Int.ofNat 1001398424, Int.ofNat 4072784193, Int.negSucc 2152153281, Int.negSucc 1192678736, Int.ofNat 1876410474, Int.negSucc 788521565,
    Int.negSucc 165644736, Int.ofNat 424174380, Int.negSucc 306250137, Int.ofNat 145812689, Int.negSucc 52564495, Int.ofNat 15127050, Int.negSucc 3568149, Int.ofNat 700119,
    Int.negSucc 115253, Int.ofNat 15991, Int.negSucc 1872, Int.ofNat 184, Int.negSucc 15, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc2_p4 : List (List Int) := [
  [
    Int.ofNat 63845421499, Int.negSucc 13272649655, Int.negSucc 109992329989, Int.ofNat 6498015572, Int.ofNat 113494541347, Int.negSucc 2097372028, Int.negSucc 119150623059, Int.negSucc 10454161014,
    Int.ofNat 120844275576, Int.ofNat 23994492762, Int.negSucc 122954776873, Int.negSucc 55604193599, Int.ofNat 130943447707, Int.ofNat 41670788748, Int.negSucc 37844067584, Int.negSucc 210220649682,
    Int.ofNat 177880606246, Int.ofNat 176049521472, Int.negSucc 224263857946, Int.negSucc 89768137828, Int.ofNat 183450774569, Int.ofNat 43440532888, Int.negSucc 133073009627, Int.negSucc 26892385819,
    Int.ofNat 88457662886, Int.ofNat 21711151072, Int.negSucc 52375464499, Int.negSucc 17704818494, Int.ofNat 27943000992, Int.ofNat 12653289363, Int.negSucc 14403573260, Int.negSucc 7569625206,
    Int.ofNat 7808318323, Int.ofNat 3584370537, Int.negSucc 4569814699, Int.negSucc 958063993, Int.ofNat 2653087002, Int.negSucc 581992177, Int.negSucc 983754653, Int.ofNat 862515391,
    Int.negSucc 195506454, Int.negSucc 166535143, Int.ofNat 193956219, Int.negSucc 111341466, Int.ofNat 45021340, Int.negSucc 14077977, Int.ofNat 3544666, Int.negSucc 734189,
    Int.ofNat 126668, Int.negSucc 18342, Int.ofNat 2238, Int.negSucc 230, Int.ofNat 19, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14036228131, Int.ofNat 4589240612, Int.ofNat 25211790924, Int.negSucc 3864795161, Int.negSucc 24865584856, Int.ofNat 6122717546, Int.ofNat 27950619478, Int.negSucc 3768329927,
    Int.negSucc 28257652303, Int.ofNat 3323241334, Int.ofNat 31528883878, Int.ofNat 3913690868, Int.negSucc 38025209833, Int.ofNat 4182923598, Int.ofNat 4058974220, Int.ofNat 64346675651,
    Int.negSucc 81017971843, Int.negSucc 29522100713, Int.ofNat 91102283710, Int.negSucc 1767877259, Int.negSucc 71482861192, Int.ofNat 14091661523, Int.ofNat 52766938065, Int.negSucc 14315507758,
    Int.negSucc 38249991196, Int.ofNat 9025531122, Int.ofNat 26071196729, Int.negSucc 3836932978, Int.negSucc 16565115392, Int.ofNat 1322461357, Int.ofNat 10016280349, Int.negSucc 1033467374,
    Int.negSucc 5690453742, Int.ofNat 1483776010, Int.ofNat 2761802646, Int.negSucc 1710219909, Int.negSucc 650172766, Int.ofNat 1150953818, Int.negSucc 434079682, Int.negSucc 138406630,
    Int.ofNat 242255763, Int.negSucc 142371116, Int.ofNat 50934933, Int.negSucc 11129076, Int.ofNat 688437, Int.ofNat 555951, Int.negSucc 280157, Int.ofNat 80472,
    Int.negSucc 17043, Int.ofNat 2862, Int.negSucc 393, Int.ofNat 45, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 26460993335, Int.ofNat 4351560259, Int.ofNat 44881558012, Int.negSucc 1009172174, Int.negSucc 47102026568, Int.negSucc 3059459099, Int.ofNat 48143875703, Int.ofNat 8519180309,
    Int.negSucc 48916373278, Int.negSucc 15945661801, Int.ofNat 47754042742, Int.ofNat 28777373729, Int.negSucc 47823561578, Int.negSucc 26455270103, Int.ofNat 18352941378, Int.ofNat 74854947979,
    Int.negSucc 44900580564, Int.negSucc 78938058702, Int.ofNat 64068081343, Int.ofNat 51419951633, Int.negSucc 54182183988, Int.negSucc 33728149675, Int.ofNat 38311217890, Int.ofNat 24571685597,
    Int.negSucc 23058483993, Int.negSucc 17966266111, Int.ofNat 11141153515, Int.ofNat 12141545084, Int.negSucc 3945550509, Int.negSucc 7702188188, Int.ofNat 870968341, Int.ofNat 4833146808,
    Int.negSucc 227702177, Int.negSucc 3042493116, Int.ofNat 534551806, Int.ofNat 1782677844, Int.negSucc 1013808287, Int.negSucc 516416780, Int.ofNat 875636981, Int.negSucc 387736244,
    Int.negSucc 66876159, Int.ofNat 199545622, Int.negSucc 148141381, Int.ofNat 71822778, Int.negSucc 26274558, Int.ofNat 7658997, Int.negSucc 1827745, Int.ofNat 362534,
    Int.negSucc 60302, Int.ofNat 8453, Int.negSucc 1000, Int.ofNat 99, Int.negSucc 8, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24167133107, Int.negSucc 5146102418, Int.negSucc 41695150880, Int.ofNat 2670861852, Int.ofNat 42958126036, Int.negSucc 1234876673, Int.negSucc 45215733487, Int.negSucc 3455765522,
    Int.ofNat 45877937056, Int.ofNat 8409788119, Int.negSucc 46871523314, Int.negSucc 20386145276, Int.ofNat 50269206390, Int.ofNat 14680467613, Int.negSucc 13896176438, Int.negSucc 81157399430,
    Int.ofNat 70788163878, Int.ofNat 65707696504, Int.negSucc 88127078993, Int.negSucc 31994447582, Int.ofNat 71635858478, Int.ofNat 14446773266, Int.negSucc 51902233904, Int.negSucc 8548717361,
    Int.ofNat 34617050287, Int.ofNat 7111626609, Int.negSucc 20608375710, Int.negSucc 6128424599, Int.ofNat 11104172965, Int.ofNat 4563730002, Int.negSucc 5832015920, Int.negSucc 2754872990,
    Int.ofNat 3220166837, Int.ofNat 1241759375, Int.negSucc 1871395902, Int.negSucc 235481253, Int.ofNat 1021755368, Int.negSucc 298763104, Int.negSucc 326168571, Int.ofNat 324812457,
    Int.negSucc 89882410, Int.negSucc 49365898, Int.ofNat 66369544, Int.negSucc 39484132, Int.ofNat 16255042, Int.negSucc 5141337, Int.ofNat 1305175, Int.negSucc 272050,
    Int.ofNat 47180, Int.negSucc 6863, Int.ofNat 841, Int.negSucc 86, Int.ofNat 7, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 129012286, Int.ofNat 680714430, Int.ofNat 186681277, Int.negSucc 1080322091, Int.ofNat 267072917, Int.ofNat 2485791455, Int.ofNat 528082800, Int.negSucc 2697323827,
    Int.negSucc 497206570, Int.ofNat 3885935679, Int.ofNat 1824666827, Int.negSucc 3736369796, Int.negSucc 3828837566, Int.ofNat 5920735888, Int.negSucc 1664622433, Int.ofNat 7342781883,
    Int.negSucc 17969442587, Int.ofNat 4122419216, Int.ofNat 17715739790, Int.negSucc 9046926931, Int.negSucc 13333861871, Int.ofNat 9700768983, Int.ofNat 10409866893, Int.negSucc 8123565225,
    Int.negSucc 8427303289, Int.ofNat 5255654020, Int.ofNat 6468351872, Int.negSucc 2558957409, Int.negSucc 4705934626, Int.ofNat 1110706398, Int.ofNat 3270164831, Int.negSucc 791734084,
    Int.negSucc 2038954910, Int.ofNat 885514972, Int.ofNat 979249375, Int.negSucc 891924956, Int.negSucc 100876853, Int.ofNat 518041753, Int.negSucc 306175927, Int.ofNat 12974873,
    Int.ofNat 102108653, Int.negSucc 88074026, Int.ofNat 45391973, Int.negSucc 17161324, Int.ofNat 5091740, Int.negSucc 1222940, Int.ofNat 241567, Int.negSucc 39521,
    Int.ofNat 5353, Int.negSucc 594, Int.ofNat 52, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13897348398, Int.ofNat 2495573976, Int.ofNat 23712148869, Int.negSucc 811556233, Int.negSucc 24728919083, Int.negSucc 937697531, Int.ofNat 25488950028, Int.ofNat 3754451898,
    Int.negSucc 25892703458, Int.negSucc 7387318143, Int.ofNat 25556664406, Int.ofNat 14111702104, Int.negSucc 26188671612, Int.negSucc 12286910102, Int.ofNat 8960003557, Int.ofNat 41608166860,
    Int.negSucc 28637482475, Int.negSucc 40176020025, Int.ofNat 38698021832, Int.ofNat 24074407745, Int.negSucc 32079563600, Int.negSucc 14465457543, Int.ofNat 22646640582, Int.ofNat 10062148156,
    Int.negSucc 14072968330, Int.negSucc 7342700836, Int.ofNat 7394394749, Int.ofNat 5005539976, Int.negSucc 3139277643, Int.negSucc 3201285608, Int.ofNat 1077213678, Int.ofNat 2026546509,
    Int.negSucc 415364722, Int.negSucc 1280505446, Int.ofNat 375189246, Int.ofNat 738715931, Int.negSucc 502631771, Int.negSucc 187366408, Int.ofNat 393742811, Int.negSucc 192165584,
    Int.negSucc 19366335, Int.ofNat 88497579, Int.negSucc 68842765, Int.ofNat 34217321, Int.negSucc 12740457, Int.ofNat 3766202, Int.negSucc 909403, Int.ofNat 182242,
    Int.negSucc 30596, Int.ofNat 4327, Int.negSucc 516, Int.ofNat 52, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8200973823, Int.negSucc 1852249856, Int.negSucc 14204573360, Int.ofNat 1082642622, Int.ofNat 14573313449, Int.negSucc 802566549, Int.negSucc 15453850459, Int.negSucc 749926410,
    Int.ofNat 15683913367, Int.ofNat 2261523720, Int.negSucc 16217666631, Int.negSucc 6354633668, Int.ofNat 17683349259, Int.ofNat 4063242560, Int.negSucc 4436212377, Int.negSucc 28798810241,
    Int.ofNat 26914301064, Int.ofNat 21638899511, Int.negSucc 32696699991, Int.negSucc 9379600572, Int.ofNat 26335493395, Int.ofNat 3366889189, Int.negSucc 19148419901, Int.negSucc 1639799284,
    Int.ofNat 12952437031, Int.ofNat 1600856635, Int.negSucc 7878078838, Int.negSucc 1703492545, Int.ofNat 4398016856, Int.ofNat 1417445633, Int.negSucc 2431736317, Int.negSucc 852615627,
    Int.ofNat 1393471785, Int.ofNat 309012960, Int.negSucc 789516648, Int.ofNat 49071144, Int.ofNat 367751773, Int.negSucc 181067085, Int.negSucc 65415575, Int.ofNat 109365497,
    Int.negSucc 46453026, Int.negSucc 3316292, Int.ofNat 15670307, Int.negSucc 10828136, Int.ofNat 4758874, Int.negSucc 1564263, Int.ofNat 407608, Int.negSucc 86617,
    Int.ofNat 15251, Int.negSucc 2247, Int.ofNat 278, Int.negSucc 29, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3327391848, Int.negSucc 379467806, Int.negSucc 5562720174, Int.negSucc 168537005, Int.ofNat 5932151481, Int.ofNat 1026688197, Int.negSucc 5860095074, Int.negSucc 1768699495,
    Int.ofNat 5960535954, Int.ofNat 3022661404, Int.negSucc 5425523905, Int.negSucc 4539187096, Int.ofNat 4944944786, Int.ofNat 4821746960, Int.negSucc 2586431937, Int.negSucc 7492442540,
    Int.ofNat 949573684, Int.ofNat 10787933712, Int.negSucc 3481198274, Int.negSucc 8493870833, Int.ofNat 3305873113, Int.ofNat 6346979735, Int.negSucc 1931790855, Int.negSucc 4764571704,
    Int.ofNat 552791411, Int.ofNat 3179562070, Int.ofNat 337634276, Int.negSucc 1737102179, Int.negSucc 786616920, Int.ofNat 878199694, Int.ofNat 865560504, Int.negSucc 591617516,
    Int.negSucc 648736306, Int.ofNat 541337946, Int.ofNat 295696937, Int.negSucc 473448672, Int.ofNat 60333373, Int.ofNat 233191504, Int.negSucc 197049398, Int.ofNat 45745890,
    Int.ofNat 42286636, Int.negSucc 52175526, Int.ofNat 32117509, Int.negSucc 14020530, Int.ofNat 4760564, Int.negSucc 1308605, Int.ofNat 297409, Int.negSucc 56558,
    Int.ofNat 9060, Int.negSucc 1226, Int.ofNat 140, Int.negSucc 13, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc2_p5 : List (List Int) := [
  [
    Int.negSucc 6716747767, Int.ofNat 1291551085, Int.ofNat 11511780643, Int.negSucc 519331948, Int.negSucc 11948260480, Int.negSucc 164602210, Int.ofNat 12404167968, Int.ofNat 1499919759,
    Int.negSucc 12601293462, Int.negSucc 3135287606, Int.ofNat 12570370206, Int.ofNat 6391650842, Int.negSucc 13122817555, Int.negSucc 5244905941, Int.ofNat 4073642327, Int.ofNat 21083405052,
    Int.negSucc 16023871719, Int.negSucc 18886188919, Int.ofNat 20844855818, Int.ofNat 10434664360, Int.negSucc 17044403637, Int.negSucc 5700233639, Int.ofNat 12058615926, Int.ofNat 3763811121,
    Int.negSucc 7668715674, Int.negSucc 2779960375, Int.ofNat 4231623942, Int.ofNat 1970937198, Int.negSucc 1977498200, Int.negSucc 1307870789, Int.ofNat 818403013, Int.ofNat 834323261,
    Int.negSucc 372933818, Int.negSucc 507543411, Int.ofNat 257057882, Int.ofNat 266848941, Int.negSucc 243591706, Int.negSucc 43422125, Int.ofNat 159313811, Int.negSucc 89966938,
    Int.negSucc 149784, Int.ofNat 34323578, Int.negSucc 28816366, Int.ofNat 14833336, Int.negSucc 5649485, Int.ofNat 1698276, Int.negSucc 415580, Int.ofNat 84213,
    Int.negSucc 14275, Int.ofNat 2036, Int.negSucc 245, Int.ofNat 24, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1877597527, Int.negSucc 502620987, Int.negSucc 3290694077, Int.ofNat 384584234, Int.ofNat 3333043228, Int.negSucc 478029881, Int.negSucc 3623422204, Int.ofNat 152162085,
    Int.ofNat 3679014502, Int.ofNat 57040755, Int.negSucc 3964419898, Int.negSucc 1026950377, Int.ofNat 4532302626, Int.ofNat 231927309, Int.negSucc 839022837, Int.negSucc 7526756506,
    Int.ofNat 8359996361, Int.ofNat 4490970142, Int.negSucc 9603985055, Int.negSucc 1097371447, Int.ofNat 7596454744, Int.negSucc 309435306, Int.negSucc 5616470014, Int.ofNat 494541407,
    Int.ofNat 3945741386, Int.negSucc 156895358, Int.negSucc 2520120509, Int.negSucc 200505453, Int.ofNat 1525210079, Int.ofNat 301708100, Int.negSucc 944799964, Int.negSucc 174109098,
    Int.ofNat 587314241, Int.negSucc 4744113, Int.negSucc 323803660, Int.ofNat 116530185, Int.ofNat 108523409, Int.negSucc 110613908, Int.ofNat 22068214, Int.ofNat 25559588,
    Int.negSucc 24563472, Int.ofNat 10599260, Int.negSucc 2123416, Int.negSucc 354466, Int.ofNat 467027, Int.negSucc 210245, Int.ofNat 64412, Int.negSucc 15152,
    Int.ofNat 2866, Int.negSucc 446, Int.ofNat 57, Int.negSucc 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2886604792, Int.negSucc 473778105, Int.negSucc 4907198229, Int.ofNat 82043660, Int.ofNat 5139203896, Int.ofNat 378178636, Int.negSucc 5238504982, Int.negSucc 979085571,
    Int.ofNat 5324113231, Int.ofNat 1832405078, Int.negSucc 5129473352, Int.negSucc 3189471306, Int.ofNat 5129649305, Int.ofNat 2972973488, Int.negSucc 1899213981, Int.negSucc 8127424482,
    Int.ofNat 4627349921, Int.ofNat 8547117148, Int.negSucc 6758545354, Int.negSucc 5489977596, Int.ofNat 5652100136, Int.ofNat 3496486812, Int.negSucc 3823512056, Int.negSucc 2456854701,
    Int.ofNat 2195800062, Int.ofNat 1673377373, Int.negSucc 1003379579, Int.negSucc 984770964, Int.ofNat 251351867, Int.ofNat 547224918, Int.ofNat 98504280, Int.negSucc 365696390,
    Int.negSucc 149587398, Int.ofNat 297607068, Int.ofNat 54151287, Int.negSucc 231474352, Int.ofNat 75494914, Int.ofNat 96212216, Int.negSucc 109192734, Int.ofNat 37644095,
    Int.ofNat 15656792, Int.negSucc 27324183, Int.ofNat 18671346, Int.negSucc 8705790, Int.ofNat 3109547, Int.negSucc 891670, Int.ofNat 210254, Int.negSucc 41327,
    Int.ofNat 6825, Int.negSucc 951, Int.ofNat 112, Int.negSucc 11, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2790550905, Int.ofNat 567177957, Int.ofNat 4798929510, Int.negSucc 266248176, Int.negSucc 4962796367, Int.ofNat 41830346, Int.ofNat 5185228970, Int.ofNat 501825582,
    Int.negSucc 5268539414, Int.negSucc 1132601125, Int.ofNat 5311934113, Int.ofNat 2493556514, Int.negSucc 5631538348, Int.negSucc 1915225156, Int.ofNat 1611531016, Int.ofNat 9121009907,
    Int.negSucc 7488142800, Int.negSucc 7657186989, Int.ofNat 9463289315, Int.ofNat 3909797533, Int.negSucc 7664657800, Int.negSucc 1924720926, Int.ofNat 5451336495, Int.ofNat 1198449267,
    Int.negSucc 3532708777, Int.negSucc 918434035, Int.ofNat 2013299971, Int.ofNat 707345997, Int.negSucc 1003225633, Int.negSucc 502539681, Int.ofNat 469737772, Int.ofNat 321009666,
    Int.negSucc 240422487, Int.negSucc 177836870, Int.ofNat 150362301, Int.ofNat 73865001, Int.negSucc 106902214, Int.ofNat 4606188, Int.ofNat 53227095, Int.negSucc 37078556,
    Int.ofNat 4464943, Int.ofNat 10431395, Int.negSucc 10016267, Int.ofNat 5428200, Int.negSucc 2130659, Int.ofNat 653963, Int.negSucc 162559, Int.ofNat 33356,
    Int.negSucc 5714, Int.ofNat 822, Int.negSucc 99, Int.ofNat 10, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 122664329, Int.negSucc 41077965, Int.ofNat 178590973, Int.ofNat 103417972, Int.negSucc 221467206, Int.negSucc 247690623, Int.ofNat 153832430, Int.ofNat 294571767,
    Int.negSucc 157197359, Int.negSucc 442804254, Int.ofNat 14127743, Int.ofNat 469792191, Int.ofNat 165401949, Int.negSucc 670229419, Int.ofNat 198943715, Int.negSucc 366147373,
    Int.ofNat 1513356907, Int.negSucc 698143754, Int.negSucc 1371535111, Int.ofNat 1008008628, Int.ofNat 1011705206, Int.negSucc 950562097, Int.negSucc 846942943, Int.ofNat 746873413,
    Int.ofNat 719967161, Int.negSucc 441306414, Int.negSucc 557028067, Int.ofNat 153177997, Int.ofNat 428068465, Int.negSucc 15716257, Int.negSucc 334950427, Int.ofNat 21304440,
    Int.ofNat 235141068, Int.negSucc 71455131, Int.negSucc 124381266, Int.ofNat 96562929, Int.ofNat 18478192, Int.negSucc 61789077, Int.ofNat 34981431, Int.negSucc 857327,
    Int.negSucc 12279451, Int.ofNat 10535166, Int.negSucc 5483523, Int.ofNat 2109452, Int.negSucc 640884, Int.ofNat 158662, Int.negSucc 32551, Int.ofNat 5585,
    Int.negSucc 804, Int.ofNat 96, Int.negSucc 9, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1800295345, Int.negSucc 324687611, Int.negSucc 3076348690, Int.ofNat 98582237, Int.ofNat 3203732516, Int.ofNat 130458691, Int.negSucc 3298793344, Int.negSucc 496182724,
    Int.ofNat 3351979541, Int.ofNat 979353836, Int.negSucc 3287706783, Int.negSucc 1835791252, Int.ofNat 3372434671, Int.ofNat 1605722938, Int.negSucc 1118521224, Int.negSucc 5400358264,
    Int.ofNat 3666913317, Int.ofNat 5167914442, Int.negSucc 4980002639, Int.negSucc 3047365542, Int.ofNat 4096960571, Int.ofNat 1781172107, Int.negSucc 2831493495, Int.negSucc 1202393956,
    Int.ofNat 1727480506, Int.ofNat 836043252, Int.negSucc 894368971, Int.negSucc 522865895, Int.ofNat 351131863, Int.ofNat 310596005, Int.negSucc 77468938, Int.negSucc 205540296,
    Int.negSucc 2855382, Int.ofNat 152640974, Int.negSucc 11800230, Int.negSucc 106746982, Int.ofNat 53288330, Int.ofNat 36925943, Int.negSucc 55083449, Int.ofNat 23271396,
    Int.ofNat 5167629, Int.negSucc 13188132, Int.ofNat 9685085, Int.negSucc 4695583, Int.ofNat 1723317, Int.negSucc 504628, Int.ofNat 121044, Int.negSucc 24140,
    Int.ofNat 4038, Int.negSucc 569, Int.ofNat 67, Int.negSucc 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 971565892, Int.ofNat 212832927, Int.ofNat 1678632638, Int.negSucc 118833543, Int.negSucc 1727043708, Int.ofNat 71947557, Int.ofNat 1822643047, Int.ofNat 112442144,
    Int.negSucc 1851376363, Int.negSucc 304145856, Int.ofNat 1899856465, Int.ofNat 785426631, Int.negSucc 2055772111, Int.negSucc 532637318, Int.ofNat 532047508, Int.ofNat 3350382960,
    Int.negSucc 3028646082, Int.negSucc 2584811385, Int.ofNat 3706679595, Int.ofNat 1171265420, Int.negSucc 2981652553, Int.negSucc 470734925, Int.ofNat 2150730767, Int.ofNat 255969144,
    Int.negSucc 1434537376, Int.negSucc 225532281, Int.ofNat 853429690, Int.ofNat 215331939, Int.negSucc 461022388, Int.negSucc 173175129, Int.ofNat 246481106, Int.ofNat 107659756,
    Int.negSucc 139916100, Int.negSucc 46140791, Int.ofNat 81799178, Int.ofNat 4097346, Int.negSucc 42172720, Int.ofNat 15678134, Int.ofNat 11019633, Int.negSucc 13025075,
    Int.ofNat 4376638, Int.ofNat 1336742, Int.negSucc 2335360, Int.ofNat 1461856, Int.negSucc 616466, Int.ofNat 197899, Int.negSucc 50767, Int.ofNat 10667,
    Int.negSucc 1862, Int.ofNat 272, Int.negSucc 33, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 577232638, Int.ofNat 82338331, Int.ofNat 976131780, Int.ofNat 7311019, Int.negSucc 1028285092, Int.negSucc 125303056, Int.ofNat 1033177670, Int.ofNat 250624948,
    Int.negSucc 1049845781, Int.negSucc 445984771, Int.ofNat 980180330, Int.ofNat 708992897, Int.negSucc 943079547, Int.negSucc 711185546, Int.ofNat 400119436, Int.ofNat 1474844323,
    Int.negSucc 558223373, Int.negSucc 1777954311, Int.ofNat 1000762140, Int.ofNat 1255112584, Int.negSucc 864867377, Int.negSucc 855861426, Int.ofNat 544715055, Int.ofNat 611426087,
    Int.negSucc 261757707, Int.negSucc 395364839, Int.ofNat 73066004, Int.ofNat 200871396, Int.ofNat 43870548, Int.negSucc 90459336, Int.negSucc 94898444, Int.ofNat 63839704,
    Int.ofNat 85202191, Int.negSucc 68570696, Int.negSucc 41886576, Int.ofNat 65584687, Int.negSucc 8562297, Int.negSucc 33143103, Int.ofNat 28685892, Int.negSucc 7084517,
    Int.negSucc 5958169, Int.ofNat 7671902, Int.negSucc 4822011, Int.ofNat 2140877, Int.negSucc 738093, Int.ofNat 205802, Int.negSucc 47409, Int.ofNat 9133,
    Int.negSucc 1481, Int.ofNat 203, Int.negSucc 23, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc2_p6 : List (List Int) := [
  [
    Int.ofNat 937985649, Int.negSucc 179518162, Int.negSucc 1608386193, Int.ofNat 68334249, Int.ofNat 1668628248, Int.ofNat 30085610, Int.negSucc 1730373267, Int.negSucc 217675464,
    Int.ofNat 1757690644, Int.ofNat 451034893, Int.negSucc 1745919350, Int.negSucc 901805356, Int.ofNat 1819836397, Int.ofNat 748282903, Int.negSucc 562881527, Int.negSucc 2928798965,
    Int.ofNat 2187871826, Int.ofNat 2639303546, Int.negSucc 2867882738, Int.negSucc 1461673127, Int.ofNat 2343114614, Int.ofNat 793524084, Int.negSucc 1642759960, Int.negSucc 516111449,
    Int.ofNat 1035978656, Int.ofNat 369165589, Int.negSucc 568525393, Int.negSucc 247202221, Int.ofNat 258036112, Int.ofNat 156150217, Int.negSucc 94838865, Int.negSucc 101455715,
    Int.ofNat 34378827, Int.ofNat 67993821, Int.negSucc 24429085, Int.negSucc 41401419, Int.ofNat 30536996, Int.ofNat 10298402, Int.negSucc 23799325, Int.ofNat 12124022,
    Int.ofNat 909496, Int.negSucc 5400878, Int.ofNat 4303711, Int.negSucc 2169647, Int.ofNat 816618, Int.negSucc 243579, Int.ofNat 59276, Int.negSucc 11962,
    Int.ofNat 2021, Int.negSucc 287, Int.ofNat 34, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 173578550, Int.ofNat 50066317, Int.ofNat 305716182, Int.negSucc 42429597, Int.negSucc 307959560, Int.ofNat 58582396, Int.ofNat 339118679, Int.negSucc 29970611,
    Int.negSucc 344409456, Int.ofNat 17744932, Int.ofNat 379628601, Int.ofNat 74288038, Int.negSucc 442922210, Int.ofNat 12417871, Int.ofNat 71444858, Int.ofNat 739638828,
    Int.negSucc 879404735, Int.negSucc 394930360, Int.ofNat 989554102, Int.ofNat 55323312, Int.negSucc 778948354, Int.ofNat 74528876, Int.ofNat 582488925, Int.negSucc 80997400,
    Int.negSucc 415690220, Int.ofNat 32576843, Int.ofNat 269553809, Int.ofNat 16953983, Int.negSucc 167939995, Int.negSucc 33083595, Int.ofNat 108849277, Int.ofNat 18651756,
    Int.negSucc 70111628, Int.ofNat 3075414, Int.ofNat 38821009, Int.negSucc 16320144, Int.negSucc 11894956, Int.ofNat 14215674, Int.negSucc 4011273, Int.negSucc 2487214,
    Int.ofNat 3082222, Int.negSucc 1614428, Int.ofNat 509316, Int.negSucc 82324, Int.negSucc 9707, Int.ofNat 11521, Int.negSucc 4410, Int.ofNat 1150,
    Int.negSucc 231, Int.ofNat 37, Int.negSucc 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 471431226, Int.ofNat 80646484, Int.ofNat 803994662, Int.negSucc 16927665, Int.negSucc 839106020, Int.negSucc 52185704, Int.ofNat 858903877, Int.ofNat 150190675,
    Int.negSucc 872342850, Int.negSucc 285403466, Int.ofNat 844576316, Int.ofNat 506706226, Int.negSucc 853285918, Int.negSucc 463449075, Int.ofNat 301244742, Int.ofNat 1357641288,
    Int.negSucc 824762554, Int.negSucc 1380701565, Int.ofNat 1177229184, Int.ofNat 858415005, Int.negSucc 979421150, Int.negSucc 524549392, Int.ofNat 665138980, Int.ofNat 358462431,
    Int.negSucc 391847657, Int.negSucc 240668826, Int.ofNat 192116221, Int.ofNat 137290377, Int.negSucc 61173231, Int.negSucc 72711872, Int.negSucc 5328165, Int.ofNat 48890755,
    Int.ofNat 20497670, Int.negSucc 42394369, Int.negSucc 8410171, Int.ofNat 34712961, Int.negSucc 11369834, Int.negSucc 14754557, Int.ofNat 16869398, Int.negSucc 5895400,
    Int.negSucc 2395339, Int.ofNat 4258455, Int.negSucc 2931130, Int.ofNat 1374359, Int.negSucc 493269, Int.ofNat 142055, Int.negSucc 33627, Int.ofNat 6633,
    Int.negSucc 1099, Int.ofNat 153, Int.negSucc 18, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 380166935, Int.negSucc 76824497, Int.negSucc 654044666, Int.ofNat 34399578, Int.ofNat 676091238, Int.negSucc 2646301, Int.negSucc 705791327, Int.negSucc 72113400,
    Int.ofNat 716820439, Int.ofNat 159687096, Int.negSucc 720287963, Int.negSucc 343972722, Int.ofNat 762037276, Int.ofNat 268394505, Int.negSucc 219443361, Int.negSucc 1233230244,
    Int.ofNat 996391651, Int.ofNat 1047449372, Int.negSucc 1269659965, Int.negSucc 540695054, Int.ofNat 1030338888, Int.ofNat 266933781, Int.negSucc 729549291, Int.negSucc 164316435,
    Int.ofNat 471124743, Int.ofNat 122017466, Int.negSucc 268778412, Int.negSucc 88957046, Int.ofNat 132458764, Int.ofNat 60255522, Int.negSucc 58626350, Int.negSucc 38653013,
    Int.ofNat 27269183, Int.ofNat 23104185, Int.negSucc 16718188, Int.negSucc 11385357, Int.ofNat 13386360, Int.ofNat 794153, Int.negSucc 7776448, Int.ofNat 4904553,
    Int.negSucc 306212, Int.negSucc 1629429, Int.ofNat 1461039, Int.negSucc 773564, Int.ofNat 299893, Int.negSucc 91322, Int.ofNat 22575, Int.negSucc 4613,
    Int.ofNat 787, Int.negSucc 113, Int.ofNat 13, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 40718749, Int.negSucc 89758, Int.negSucc 66167785, Int.negSucc 10740941, Int.ofNat 72801942, Int.ofNat 30697596, Int.negSucc 66528204, Int.negSucc 41728817,
    Int.ofNat 67520333, Int.ofNat 65937695, Int.negSucc 49995569, Int.negSucc 81632566, Int.ofNat 30429527, Int.ofNat 101808133, Int.negSucc 39868294, Int.negSucc 35930287,
    Int.negSucc 123113336, Int.ofNat 158236477, Int.ofNat 85761646, Int.negSucc 163312195, Int.negSucc 55745822, Int.ofNat 136723495, Int.ofNat 55145504, Int.negSucc 103812401,
    Int.negSucc 56411676, Int.ofNat 62725207, Int.ofNat 49387626, Int.negSucc 24204905, Int.negSucc 42850280, Int.ofNat 4860433, Int.ofNat 37083822, Int.negSucc 4308351,
    Int.negSucc 27435498, Int.ofNat 9973537, Int.ofNat 14577805, Int.negSucc 12691568, Int.negSucc 1542617, Int.ofNat 7799632, Int.negSucc 4866394, Int.ofNat 411916,
    Int.ofNat 1523565, Int.negSucc 1427298, Int.ofNat 782632, Int.negSucc 314944, Int.ofNat 99967, Int.negSucc 25880, Int.ofNat 5564, Int.negSucc 1003,
    Int.ofNat 152, Int.negSucc 19, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 239149630, Int.ofNat 43143668, Int.ofNat 409038454, Int.negSucc 12277757, Int.negSucc 425549824, Int.negSucc 18299259, Int.ofNat 438178478, Int.ofNat 67325698,
    Int.negSucc 444961163, Int.negSucc 132028874, Int.ofNat 435458769, Int.ofNat 245202920, Int.negSucc 446346006, Int.negSucc 215921279, Int.ofNat 148174220, Int.ofNat 713997268,
    Int.negSucc 478657198, Int.negSucc 688339048, Int.ofNat 656222138, Int.ofNat 407322279, Int.negSucc 541381892, Int.negSucc 236327804, Int.ofNat 372774868, Int.ofNat 157453051,
    Int.negSucc 227269104, Int.negSucc 107204257, Int.ofNat 118800441, Int.ofNat 63759197, Int.negSucc 46576992, Int.negSucc 35432052, Int.ofNat 8587671, Int.ofNat 23545449,
    Int.ofNat 2922959, Int.negSucc 19068727, Int.negSucc 436299, Int.ofNat 14611802, Int.negSucc 6345959, Int.negSucc 5597787, Int.ofNat 7519412, Int.negSucc 2988527,
    Int.negSucc 838252, Int.ofNat 1848694, Int.negSucc 1329412, Int.ofNat 638411, Int.negSucc 232966, Int.ofNat 67954, Int.negSucc 16253, Int.ofNat 3234,
    Int.negSucc 540, Int.ofNat 76, Int.negSucc 9, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 139513717, Int.negSucc 28894629, Int.negSucc 240439703, Int.ofNat 13678296, Int.ofNat 248078545, Int.negSucc 3379287, Int.negSucc 259741679, Int.negSucc 23862161,
    Int.ofNat 263780180, Int.ofNat 54935367, Int.negSucc 266242188, Int.negSucc 122690138, Int.ofNat 283574489, Int.ofNat 92785540, Int.negSucc 78686773, Int.negSucc 460378118,
    Int.ofNat 383605701, Int.ofNat 380368519, Int.negSucc 483678353, Int.negSucc 189133309, Int.ofNat 391200014, Int.ofNat 87893901, Int.negSucc 277560084, Int.negSucc 51764154,
    Int.ofNat 180698815, Int.ofNat 38996349, Int.negSucc 104600297, Int.negSucc 29491014, Int.ofNat 52862976, Int.ofNat 20526256, Int.negSucc 24355729, Int.negSucc 13161178,
    Int.ofNat 11704965, Int.ofNat 7572117, Int.negSucc 6913762, Int.negSucc 3371336, Int.ofNat 4959610, Int.negSucc 151742, Int.negSucc 2578005, Int.ofNat 1781192,
    Int.negSucc 199300, Int.negSucc 520869, Int.ofNat 496046, Int.negSucc 268652, Int.ofNat 105534, Int.negSucc 32430, Int.ofNat 8072, Int.negSucc 1658,
    Int.ofNat 284, Int.negSucc 41, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23951228, Int.negSucc 1837009, Int.negSucc 39764751, Int.negSucc 3137755, Int.ofNat 42736034, Int.ofNat 11230482, Int.negSucc 41137255, Int.negSucc 17059900,
    Int.ofNat 41753554, Int.ofNat 28002295, Int.negSucc 35439377, Int.negSucc 38167000, Int.ofNat 29197055, Int.ofNat 43820388, Int.negSucc 20004979, Int.negSucc 42169493,
    Int.negSucc 21891064, Int.ofNat 83127617, Int.ofNat 1673149, Int.negSucc 73209145, Int.ofNat 3893522, Int.ofNat 56994902, Int.ofNat 2813344, Int.negSucc 42448012,
    Int.negSucc 9367620, Int.ofNat 26339260, Int.ofNat 11623195, Int.negSucc 11374694, Int.negSucc 12456453, Int.ofNat 3489308, Int.ofNat 12078142, Int.negSucc 2639367,
    Int.negSucc 9299381, Int.ofNat 4244396, Int.ofNat 4876150, Int.negSucc 4909806, Int.negSucc 222611, Int.ofNat 2857446, Int.negSucc 1964236, Int.ofNat 271352,
    Int.ofNat 546919, Int.negSucc 559500, Int.ofNat 320631, Int.negSucc 133520, Int.ofNat 43689, Int.negSucc 11638, Int.ofNat 2572, Int.negSucc 476,
    Int.ofNat 74, Int.negSucc 9, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc2_p7 : List (List Int) := [
  [
    Int.negSucc 85913937, Int.ofNat 15496268, Int.ofNat 146973439, Int.negSucc 4340246, Int.negSucc 152877550, Int.negSucc 6674261, Int.ofNat 157395485, Int.ofNat 24312630,
    Int.negSucc 159821568, Int.negSucc 47631916, Int.ofNat 156285603, Int.ofNat 88215184, Int.negSucc 160165558, Int.negSucc 77800032, Int.ofNat 53103914, Int.ofNat 256285736,
    Int.negSucc 171224372, Int.negSucc 247304732, Int.ofNat 235194903, Int.ofNat 146335280, Int.negSucc 194029249, Int.negSucc 84716972, Int.ofNat 133337573, Int.ofNat 56244535,
    Int.negSucc 81162382, Int.negSucc 38044039, Int.ofNat 42417856, Int.ofNat 22288040, Int.negSucc 16512422, Int.negSucc 12153312, Int.ofNat 2783291, Int.ofNat 8118425,
    Int.ofNat 1362327, Int.negSucc 6763004, Int.negSucc 372569, Int.ofNat 5312442, Int.negSucc 2208492, Int.negSucc 2087339, Int.ofNat 2726428, Int.negSucc 1064015,
    Int.negSucc 317409, Int.ofNat 674843, Int.negSucc 482406, Int.ofNat 231014, Int.negSucc 84157, Int.ofNat 24519, Int.negSucc 5859, Int.ofNat 1165,
    Int.negSucc 194, Int.ofNat 27, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 55706978, Int.negSucc 11132261, Int.negSucc 95835795, Int.ofNat 4690841, Int.ofNat 99076465, Int.ofNat 270845, Int.negSucc 103241714, Int.negSucc 11312487,
    Int.ofNat 104843236, Int.ofNat 24530518, Int.negSucc 104818701, Int.negSucc 51308832, Int.ofNat 110529968, Int.ofNat 40845930, Int.negSucc 32063969, Int.negSucc 178949032,
    Int.ofNat 141227787, Int.ofNat 154087350, Int.negSucc 181692098, Int.negSucc 80595814, Int.ofNat 147516240, Int.ofNat 40170263, Int.negSucc 103609456, Int.negSucc 24565599,
    Int.ofNat 66316277, Int.ofNat 17533435, Int.negSucc 37553160, Int.negSucc 11894061, Int.ofNat 17994769, Int.ofNat 7578869, Int.negSucc 7246202, Int.negSucc 4959641,
    Int.ofNat 2859206, Int.ofNat 3325694, Int.negSucc 1744879, Int.negSucc 1979390, Int.ofNat 1767717, Int.ofNat 394150, Int.negSucc 1253727, Int.ofNat 696909,
    Int.ofNat 12818, Int.negSucc 280171, Int.ofNat 233658, Int.negSucc 120352, Int.ofNat 45942, Int.negSucc 13848, Int.ofNat 3398, Int.negSucc 690,
    Int.ofNat 117, Int.negSucc 16, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7942492, Int.ofNat 2246039, Int.ofNat 13989031, Int.negSucc 1812150, Int.negSucc 14096276, Int.ofNat 2427030, Int.ofNat 15436768, Int.negSucc 1097562,
    Int.negSucc 15686850, Int.ofNat 362727, Int.ofNat 17053753, Int.ofNat 3731654, Int.negSucc 19813691, Int.ofNat 21640, Int.ofNat 3103187, Int.ofNat 33314771,
    Int.negSucc 38531273, Int.negSucc 18112126, Int.ofNat 43652475, Int.ofNat 2728491, Int.negSucc 34185410, Int.ofNat 3303451, Int.ofNat 25131574, Int.negSucc 3776426,
    Int.negSucc 17704809, Int.ofNat 1877666, Int.ofNat 11394366, Int.ofNat 109680, Int.negSucc 6938703, Int.negSucc 883462, Int.ofNat 4301976, Int.ofNat 522166,
    Int.negSucc 2661747, Int.ofNat 164150, Int.ofNat 1447923, Int.negSucc 602574, Int.negSucc 454987, Int.ofNat 523741, Int.negSucc 132187, Int.negSucc 103542,
    Int.ofNat 114910, Int.negSucc 55296, Int.ofNat 14581, Int.negSucc 659, Int.negSucc 1328, Int.ofNat 733, Int.negSucc 242, Int.ofNat 59,
    Int.negSucc 11, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15503158, Int.ofNat 2581416, Int.ofNat 26421226, Int.negSucc 396976, Int.negSucc 27595779, Int.negSucc 2023931, Int.ofNat 28168362, Int.ofNat 5294477,
    Int.negSucc 28593734, Int.negSucc 9884018, Int.ofNat 27495821, Int.ofNat 17109500, Int.negSucc 27554306, Int.negSucc 15989332, Int.ofNat 10063004, Int.ofNat 43639676,
    Int.negSucc 24755464, Int.negSucc 45924943, Int.ofNat 36565085, Int.ofNat 29324141, Int.negSucc 30684974, Int.negSucc 18246413, Int.ofNat 20644277, Int.ofNat 12503024,
    Int.negSucc 11936561, Int.negSucc 8247062, Int.ofNat 5698578, Int.ofNat 4462561, Int.negSucc 1564660, Int.negSucc 2173895, Int.negSucc 581064, Int.ofNat 1469269,
    Int.ofNat 1014740, Int.negSucc 1409400, Int.negSucc 486666, Int.ofNat 1252560, Int.negSucc 321586, Int.negSucc 575595, Int.ofNat 596154, Int.negSucc 189120,
    Int.negSucc 97521, Int.ofNat 154214, Int.negSucc 103279, Int.ofNat 47705, Int.negSucc 16946, Int.ofNat 4842, Int.negSucc 1138, Int.ofNat 223,
    Int.negSucc 36, Int.ofNat 5, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15792733, Int.negSucc 2965630, Int.negSucc 27083168, Int.ofNat 981506, Int.ofNat 28096134, Int.ofNat 812810, Int.negSucc 29058238, Int.negSucc 4021476,
    Int.ofNat 29502104, Int.ofNat 8117755, Int.negSucc 29070546, Int.negSucc 15611548, Int.ofNat 30120644, Int.ofNat 13325378, Int.negSucc 9486103, Int.negSucc 48419987,
    Int.ofNat 34541260, Int.ofNat 44810729, Int.negSucc 46254798, Int.negSucc 25391249, Int.ofNat 37923500, Int.ofNat 13953412, Int.negSucc 26254829, Int.negSucc 8985420,
    Int.ofNat 16316444, Int.ofNat 6116926, Int.negSucc 8855942, Int.negSucc 3673302, Int.ofNat 3798924, Int.ofNat 2056832, Int.negSucc 1043484, Int.negSucc 1369445,
    Int.ofNat 84597, Int.ofNat 1102045, Int.negSucc 94649, Int.negSucc 831017, Int.ofNat 424193, Int.ofNat 298013, Int.negSucc 451153, Int.ofNat 193851,
    Int.ofNat 41383, Int.negSucc 109556, Int.ofNat 81246, Int.negSucc 39669, Int.ofNat 14644, Int.negSucc 4310, Int.ofNat 1038, Int.negSucc 207,
    Int.ofNat 34, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8097175, Int.ofNat 1624082, Int.ofNat 13939162, Int.negSucc 678154, Int.negSucc 14400730, Int.negSucc 36234, Int.ofNat 15009498, Int.ofNat 1644169,
    Int.negSucc 15240311, Int.negSucc 3570184, Int.ofNat 15223948, Int.ofNat 7449118, Int.negSucc 16066988, Int.negSucc 5927924, Int.ofNat 4617717, Int.ofNat 26043360,
    Int.negSucc 20555543, Int.negSucc 22361680, Int.ofNat 26469017, Int.ofNat 11626298, Int.negSucc 21473815, Int.negSucc 5707200, Int.ofNat 15037265, Int.ofNat 3427395,
    Int.negSucc 9616305, Int.negSucc 2402360, Int.ofNat 5461432, Int.ofNat 1578867, Int.negSucc 2610812, Int.negSucc 975000, Int.ofNat 1020130, Int.ofNat 645543,
    Int.negSucc 370378, Int.negSucc 458218, Int.ofNat 218888, Int.ofNat 292581, Int.negSucc 243563, Int.negSucc 68015, Int.ofNat 184559, Int.negSucc 99263,
    Int.negSucc 4215, Int.ofNat 42087, Int.negSucc 34526, Int.ofNat 17675, Int.negSucc 6726, Int.ofNat 2023, Int.negSucc 496, Int.ofNat 100,
    Int.negSucc 17, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2031509, Int.negSucc 464396, Int.negSucc 3526588, Int.ofNat 266003, Int.ofNat 3610544, Int.negSucc 199419, Int.negSucc 3826324, Int.negSucc 183399,
    Int.ofNat 3886258, Int.ofNat 571871, Int.negSucc 3993270, Int.negSucc 1564261, Int.ofNat 4372377, Int.ofNat 990930, Int.negSucc 1020071, Int.negSucc 7205011,
    Int.ofNat 6719521, Int.ofNat 5269417, Int.negSucc 8151557, Int.negSucc 2145289, Int.ofNat 6497552, Int.ofNat 629963, Int.negSucc 4630099, Int.negSucc 205093,
    Int.ofNat 3091428, Int.ofNat 192100, Int.negSucc 1869668, Int.negSucc 221217, Int.ofNat 1013800, Int.ofNat 195108, Int.negSucc 517504, Int.negSucc 128050,
    Int.ofNat 268742, Int.ofNat 55902, Int.negSucc 146266, Int.negSucc 909, Int.ofNat 74788, Int.negSucc 28721, Int.negSucc 20901, Int.ofNat 24750,
    Int.negSucc 8121, Int.negSucc 2929, Int.ofNat 4794, Int.negSucc 2988, Int.ofNat 1262, Int.negSucc 406, Int.ofNat 104, Int.negSucc 22,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 504085, Int.negSucc 54879, Int.negSucc 844106, Int.negSucc 36039, Int.ofNat 898495, Int.ofNat 172047, Int.negSucc 885232, Int.negSucc 289123,
    Int.ofNat 897785, Int.ofNat 486161, Int.negSucc 806146, Int.negSucc 711821, Int.ofNat 722315, Int.ofNat 773445, Int.negSucc 399996, Int.negSucc 1074485,
    Int.ofNat 6584, Int.ofNat 1670282, Int.negSucc 418367, Int.negSucc 1352336, Int.ofNat 434412, Int.ofNat 1006972, Int.negSucc 238836, Int.negSucc 744506,
    Int.ofNat 46986, Int.ofNat 481623, Int.ofNat 65030, Int.negSucc 237973, Int.negSucc 128372, Int.ofNat 98323, Int.ofNat 149372, Int.negSucc 65981,
    Int.negSucc 120732, Int.ofNat 75881, Int.ofNat 61421, Int.negSucc 77242, Int.ofNat 3721, Int.ofNat 41713, Int.negSucc 32200, Int.ofNat 6257,
    Int.ofNat 7782, Int.negSucc 8857, Int.ofNat 5308, Int.negSucc 2281, Int.ofNat 765, Int.negSucc 208, Int.ofNat 47, Int.negSucc 8,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc2_p8 : List (List Int) := [
  [
    Int.negSucc 898771, Int.ofNat 156074, Int.ofNat 1535027, Int.negSucc 33871, Int.negSucc 1599483, Int.negSucc 93457, Int.ofNat 1640226, Int.ofNat 281025,
    Int.negSucc 1664781, Int.negSucc 535549, Int.ofNat 1614895, Int.ofNat 957429, Int.negSucc 1636937, Int.negSucc 871070, Int.ofNat 570940, Int.ofNat 2602973,
    Int.negSucc 1610757, Int.negSucc 2628267, Int.ofNat 2291436, Int.ofNat 1620166, Int.negSucc 1909096, Int.negSucc 973877, Int.ofNat 1301488, Int.ofNat 656755,
    Int.negSucc 776607, Int.negSucc 437897, Int.ofNat 393472, Int.ofNat 244833, Int.negSucc 136882, Int.negSucc 124486, Int.ofNat 430, Int.ofNat 83035,
    Int.ofNat 35812, Int.negSucc 75028, Int.negSucc 16208, Int.ofNat 63680, Int.negSucc 20620, Int.negSucc 27593, Int.ofNat 31458, Int.negSucc 10999,
    Int.negSucc 4496, Int.ofNat 7995, Int.negSucc 5512, Int.ofNat 2589, Int.negSucc 930, Int.ofNat 268, Int.negSucc 63, Int.ofNat 12,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 602921, Int.negSucc 111163, Int.negSucc 1033130, Int.ofNat 33485, Int.ofNat 1072701, Int.ofNat 39199, Int.negSucc 1107142, Int.negSucc 162717,
    Int.ofNat 1123841, Int.ofNat 322870, Int.negSucc 1102722, Int.negSucc 607886, Int.ofNat 1136509, Int.ofNat 528352, Int.negSucc 366884, Int.negSucc 1822131,
    Int.ofNat 1256778, Int.ofNat 1724207, Int.negSucc 1707773, Int.negSucc 998833, Int.ofNat 1405733, Int.ofNat 561532, Int.negSucc 969068, Int.negSucc 365301,
    Int.ofNat 596840, Int.ofNat 245946, Int.negSucc 319908, Int.negSucc 142963, Int.ofNat 131920, Int.ofNat 76643, Int.negSucc 29241, Int.negSucc 51150,
    Int.negSucc 4765, Int.ofNat 43461, Int.ofNat 966, Int.negSucc 34631, Int.ofNat 15237, Int.ofNat 13475, Int.negSucc 18273, Int.ofNat 7341,
    Int.ofNat 2008, Int.negSucc 4520, Int.ofNat 3269, Int.negSucc 1576, Int.ofNat 577, Int.negSucc 168, Int.ofNat 40, Int.negSucc 8,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 291556, Int.ofNat 55256, Int.ofNat 500397, Int.negSucc 18651, Int.negSucc 518665, Int.negSucc 13559, Int.ofNat 536954, Int.ofNat 72764,
    Int.negSucc 545081, Int.negSucc 147805, Int.ofNat 537647, Int.ofNat 286041, Int.negSucc 558387, Int.negSucc 242619, Int.ofNat 173546, Int.ofNat 898703,
    Int.negSucc 648280, Int.negSucc 824685, Int.ofNat 865143, Int.ofNat 462448, Int.negSucc 708495, Int.negSucc 250004, Int.ofNat 490466, Int.ofNat 158878,
    Int.negSucc 305846, Int.negSucc 107450, Int.ofNat 167452, Int.ofNat 63731, Int.negSucc 72899, Int.negSucc 35062, Int.ofNat 20623, Int.ofNat 23447,
    Int.negSucc 1939, Int.negSucc 19367, Int.ofNat 1681, Int.ofNat 14915, Int.negSucc 7645, Int.negSucc 5400, Int.ofNat 8197, Int.negSucc 3534,
    Int.negSucc 748, Int.ofNat 1997, Int.negSucc 1484, Int.ofNat 726, Int.negSucc 268, Int.ofNat 79, Int.negSucc 19, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 114468, Int.negSucc 22068, Int.negSucc 196667, Int.ofNat 7925, Int.ofNat 203618, Int.ofNat 3992, Int.negSucc 211201, Int.negSucc 27108,
    Int.ofNat 214405, Int.ofNat 55986, Int.negSucc 212155, Int.negSucc 110345, Int.ofNat 221394, Int.ofNat 92072, Int.negSucc 67132, Int.negSucc 357212,
    Int.ofNat 264540, Int.ofNat 321487, Int.negSucc 349394, Int.negSucc 176385, Int.ofNat 285239, Int.ofNat 92709, Int.negSucc 197887, Int.negSucc 57855,
    Int.ofNat 124263, Int.ofNat 39211, Int.negSucc 68851, Int.negSucc 23544, Int.ofNat 30830, Int.ofNat 13155, Int.negSucc 9644, Int.negSucc 8822,
    Int.ofNat 1755, Int.ofNat 7178, Int.negSucc 1154, Int.negSucc 5412, Int.ofNat 3057, Int.ofNat 1856, Int.negSucc 3063, Int.ofNat 1382,
    Int.ofNat 241, Int.negSucc 739, Int.ofNat 559, Int.negSucc 276, Int.ofNat 102, Int.negSucc 30, Int.ofNat 7, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 38228, Int.ofNat 7459, Int.ofNat 65729, Int.negSucc 2788, Int.negSucc 67997, Int.negSucc 1020, Int.ofNat 70624, Int.ofNat 8710,
    Int.negSucc 71697, Int.negSucc 18219, Int.ofNat 71099, Int.ofNat 36389, Int.negSucc 74445, Int.negSucc 29999, Int.ofNat 22170, Int.ofNat 120333,
    Int.negSucc 90707, Int.negSucc 106812, Int.ofNat 118980, Int.ofNat 57661, Int.negSucc 96919, Int.negSucc 29647, Int.ofNat 67321, Int.ofNat 18224,
    Int.negSucc 42465, Int.negSucc 12360, Int.ofNat 23713, Int.ofNat 7480, Int.negSucc 10804, Int.negSucc 4221, Int.ofNat 3570, Int.ofNat 2840,
    Int.negSucc 806, Int.negSucc 2293, Int.ofNat 492, Int.ofNat 1705, Int.negSucc 1031, Int.negSucc 561, Int.ofNat 987, Int.negSucc 459,
    Int.negSucc 68, Int.ofNat 236, Int.negSucc 181, Int.ofNat 90, Int.negSucc 33, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11124, Int.negSucc 2189, Int.negSucc 19138, Int.ofNat 841, Int.ofNat 19787, Int.ofNat 230, Int.negSucc 20571, Int.negSucc 2461,
    Int.ofNat 20884, Int.ofNat 5200, Int.negSucc 20742, Int.negSucc 10490, Int.ofNat 21772, Int.ofNat 8569, Int.negSucc 6395, Int.negSucc 35242,
    Int.ofNat 26903, Int.ofNat 30961, Int.negSucc 35117, Int.negSucc 16507, Int.ofNat 28559, Int.ofNat 8338, Int.negSucc 19851, Int.negSucc 5060,
    Int.ofNat 12560, Int.ofNat 3431, Int.negSucc 7051, Int.negSucc 2086, Int.ofNat 3250, Int.ofNat 1185, Int.negSucc 1110, Int.negSucc 800,
    Int.ofNat 279, Int.ofNat 644, Int.negSucc 164, Int.negSucc 474, Int.ofNat 301, Int.ofNat 151, Int.negSucc 280, Int.ofNat 133,
    Int.ofNat 17, Int.negSucc 66, Int.ofNat 51, Int.negSucc 25, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2862, Int.ofNat 567, Int.ofNat 4926, Int.negSucc 222, Int.negSucc 5090, Int.negSucc 46, Int.ofNat 5296, Int.ofNat 619,
    Int.negSucc 5377, Int.negSucc 1318, Int.ofNat 5346, Int.ofNat 2680, Int.negSucc 5622, Int.negSucc 2174, Int.ofNat 1634, Int.ofNat 9110,
    Int.negSucc 7018, Int.negSucc 7942, Int.ofNat 9129, Int.ofNat 4193, Int.negSucc 7414, Int.negSucc 2089, Int.ofNat 5155, Int.ofNat 1254,
    Int.negSucc 3269, Int.negSucc 849, Int.ofNat 1842, Int.ofNat 518, Int.negSucc 855, Int.negSucc 295, Int.ofNat 298, Int.ofNat 200,
    Int.negSucc 79, Int.negSucc 161, Int.ofNat 45, Int.ofNat 118, Int.negSucc 77, Int.negSucc 36, Int.ofNat 70, Int.negSucc 34,
    Int.negSucc 4, Int.ofNat 16, Int.negSucc 13, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 657, Int.negSucc 130, Int.negSucc 1131, Int.ofNat 51, Int.ofNat 1169, Int.ofNat 8, Int.negSucc 1216, Int.negSucc 139,
    Int.ofNat 1235, Int.ofNat 299, Int.negSucc 1229, Int.negSucc 612, Int.ofNat 1294, Int.ofNat 494, Int.negSucc 373, Int.negSucc 2099,
    Int.ofNat 1627, Int.ofNat 1819, Int.negSucc 2111, Int.negSucc 954, Int.ofNat 1713, Int.ofNat 470, Int.negSucc 1191, Int.negSucc 279,
    Int.ofNat 756, Int.ofNat 189, Int.negSucc 427, Int.negSucc 115, Int.ofNat 199, Int.ofNat 66, Int.negSucc 70, Int.negSucc 44,
    Int.ofNat 19, Int.ofNat 36, Int.negSucc 11, Int.negSucc 26, Int.ofNat 17, Int.ofNat 8, Int.negSucc 16, Int.ofNat 7,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc2_p9 : List (List Int) := [
  [
    Int.negSucc 135, Int.ofNat 27, Int.ofNat 233, Int.negSucc 10, Int.negSucc 241, Int.negSucc 1, Int.ofNat 251, Int.ofNat 28,
    Int.negSucc 255, Int.negSucc 61, Int.ofNat 253, Int.ofNat 125, Int.negSucc 267, Int.negSucc 101, Int.ofNat 76, Int.ofNat 434,
    Int.negSucc 338, Int.negSucc 374, Int.ofNat 437, Int.ofNat 195, Int.negSucc 355, Int.negSucc 95, Int.ofNat 246, Int.ofNat 56,
    Int.negSucc 156, Int.negSucc 38, Int.ofNat 88, Int.ofNat 23, Int.negSucc 41, Int.negSucc 13, Int.ofNat 14, Int.ofNat 9,
    Int.negSucc 4, Int.negSucc 7, Int.ofNat 2, Int.ofNat 5, Int.negSucc 3, Int.negSucc 1, Int.ofNat 3, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 25, Int.negSucc 5, Int.negSucc 43, Int.ofNat 2, Int.ofNat 44, Int.ofNat 0, Int.negSucc 46, Int.negSucc 5,
    Int.ofNat 47, Int.ofNat 11, Int.negSucc 47, Int.negSucc 23, Int.ofNat 49, Int.ofNat 18, Int.negSucc 14, Int.negSucc 80,
    Int.ofNat 63, Int.ofNat 69, Int.negSucc 81, Int.negSucc 36, Int.ofNat 66, Int.ofNat 17, Int.negSucc 46, Int.negSucc 10,
    Int.ofNat 29, Int.ofNat 7, Int.negSucc 16, Int.negSucc 4, Int.ofNat 7, Int.ofNat 2, Int.negSucc 2, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4, Int.ofNat 0, Int.ofNat 7, Int.negSucc 0, Int.negSucc 7, Int.negSucc 0, Int.ofNat 7, Int.ofNat 0,
    Int.negSucc 8, Int.negSucc 1, Int.ofNat 7, Int.ofNat 3, Int.negSucc 8, Int.negSucc 3, Int.ofNat 2, Int.ofNat 13,
    Int.negSucc 10, Int.negSucc 11, Int.ofNat 13, Int.ofNat 6, Int.negSucc 11, Int.negSucc 2, Int.ofNat 7, Int.ofNat 1,
    Int.negSucc 4, Int.negSucc 1, Int.ofNat 2, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 2,
    Int.ofNat 1, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHA_btenc2_M : List (List Int) := st_LHA_btenc2_p0 ++ st_LHA_btenc2_p1 ++ st_LHA_btenc2_p2 ++ st_LHA_btenc2_p3 ++ st_LHA_btenc2_p4 ++ st_LHA_btenc2_p5 ++ st_LHA_btenc2_p6 ++ st_LHA_btenc2_p7 ++ st_LHA_btenc2_p8 ++ st_LHA_btenc2_p9
def st_LHA_btenc2 : List (List Int) × Nat := (st_LHA_btenc2_M, 229004)
theorem cert_LHA_btenc2 :
    bTube2DEq (fStageBTenChunk false false 8 4 raw_sep_bL_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_LHA_btenc2 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrHH_C2b0

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_HH_ccc5_p0 : List (List Int) := [
  [
    Int.negSucc 2399417221710, Int.ofNat 4670178120654, Int.negSucc 4289797461595, Int.ofNat 3680910548430, Int.negSucc 2897546280415, Int.ofNat 2030646824308, Int.negSucc 1196166838495, Int.ofNat 505854042477,
    Int.negSucc 33545421381, Int.negSucc 205977055645, Int.ofNat 254918330196, Int.negSucc 189257986689, Int.ofNat 86969288522, Int.negSucc 2902571526, Int.negSucc 40588761057, Int.ofNat 47547964662,
    Int.negSucc 34511315737, Int.ofNat 17518308871, Int.negSucc 5496935127, Int.ofNat 88738893, Int.ofNat 971799095, Int.negSucc 471344845, Int.negSucc 6364579, Int.ofNat 106013726,
    Int.negSucc 26293583, Int.negSucc 26010003, Int.ofNat 19379118, Int.ofNat 5458207, Int.negSucc 9018781, Int.ofNat 1233999, Int.ofNat 5730865, Int.negSucc 3669747,
    Int.negSucc 301056, Int.ofNat 3678737, Int.negSucc 3386899, Int.ofNat 2861176, Int.negSucc 2235348, Int.negSucc 2520426, Int.ofNat 2604307, Int.negSucc 7595275,
    Int.ofNat 4097144, Int.ofNat 1249651, Int.negSucc 2768033, Int.ofNat 9291587, Int.negSucc 2658659, Int.negSucc 3367977, Int.ofNat 3711611, Int.negSucc 4677884,
    Int.negSucc 1367816, Int.ofNat 9103879, Int.ofNat 452209, Int.negSucc 9588605, Int.negSucc 1646697, Int.ofNat 4561351, Int.negSucc 389711, Int.negSucc 2400433,
    Int.ofNat 865986, Int.ofNat 2057938, Int.ofNat 1325084, Int.ofNat 559898, Int.negSucc 549096, Int.negSucc 1268997, Int.negSucc 1140765, Int.negSucc 623720,
    Int.negSucc 5691, Int.ofNat 429688, Int.ofNat 511774, Int.ofNat 364404, Int.ofNat 178290, Int.ofNat 45057, Int.negSucc 36506, Int.negSucc 60085,
    Int.negSucc 49046, Int.negSucc 34838, Int.negSucc 18726, Int.negSucc 8770, Int.negSucc 3985, Int.negSucc 1233, Int.negSucc 529, Int.negSucc 102
],
  [
    Int.ofNat 854729599324, Int.negSucc 1675749382957, Int.ofNat 1568434408337, Int.negSucc 1376061197856, Int.ofNat 1098158089349, Int.negSucc 758822154173, Int.ofNat 407222340336, Int.negSucc 102932531110,
    Int.negSucc 106363957429, Int.ofNat 202579704613, Int.negSucc 201273417702, Int.ofNat 141003058271, Int.negSucc 65034308370, Int.ofNat 5044342719, Int.ofNat 26079318074, Int.negSucc 31732681840,
    Int.ofNat 23259795979, Int.negSucc 11774395892, Int.ofNat 3560505412, Int.ofNat 86597316, Int.negSucc 721639581, Int.ofNat 296330778, Int.ofNat 53392540, Int.negSucc 95190661,
    Int.ofNat 12480487, Int.ofNat 38431336, Int.negSucc 20448757, Int.negSucc 3919263, Int.ofNat 14095109, Int.negSucc 4160325, Int.negSucc 957541, Int.ofNat 1182590,
    Int.ofNat 1928843, Int.ofNat 1792958, Int.negSucc 5634761, Int.ofNat 8203946, Int.negSucc 6214285, Int.negSucc 5617913, Int.ofNat 6415670, Int.negSucc 15357207,
    Int.ofNat 7558684, Int.ofNat 2890992, Int.negSucc 5226245, Int.ofNat 18207574, Int.negSucc 5364710, Int.negSucc 6468244, Int.ofNat 7279560, Int.negSucc 9524578,
    Int.negSucc 2474668, Int.ofNat 18258284, Int.ofNat 590401, Int.negSucc 19134947, Int.negSucc 3117668, Int.ofNat 9028106, Int.negSucc 774196, Int.negSucc 4745951,
    Int.ofNat 1697263, Int.ofNat 4119562, Int.ofNat 2664885, Int.ofNat 1132815, Int.negSucc 1155362, Int.negSucc 2571276, Int.negSucc 2202163, Int.negSucc 1268026,
    Int.negSucc 44087, Int.ofNat 920018, Int.ofNat 1003988, Int.ofNat 706747, Int.ofNat 382053, Int.ofNat 74733, Int.negSucc 75200, Int.negSucc 112732,
    Int.negSucc 104054, Int.negSucc 66848, Int.negSucc 37454, Int.negSucc 18151, Int.negSucc 7223, Int.negSucc 2876, Int.negSucc 841, Int.negSucc 286
],
  [
    Int.ofNat 4770668188273, Int.negSucc 9266696849370, Int.ofNat 8465682393653, Int.negSucc 7212712674726, Int.ofNat 5643100282030, Int.negSucc 3949065026957, Int.ofNat 2350255623341, Int.negSucc 1042830316275,
    Int.ofNat 147239509614, Int.ofNat 320584088922, Int.negSucc 440681407823, Int.ofNat 348031324045, Int.negSucc 179614387850, Int.ofNat 33007104716, Int.ofNat 49114687002, Int.negSucc 69545441510,
    Int.ofNat 53776732087, Int.negSucc 28414031331, Int.ofNat 9256761524, Int.negSucc 238151812, Int.negSucc 1681296382, Int.ofNat 870752464, Int.negSucc 22908426, Int.negSucc 178667254,
    Int.ofNat 50102079, Int.ofNat 56056998, Int.negSucc 40350395, Int.negSucc 3769325, Int.ofNat 22379178, Int.negSucc 7431188, Int.negSucc 3526566, Int.ofNat 3709686,
    Int.ofNat 2211549, Int.ofNat 202907, Int.negSucc 4998995, Int.ofNat 8651172, Int.negSucc 6839416, Int.negSucc 5519738, Int.ofNat 6555874, Int.negSucc 15337626,
    Int.ofNat 7594460, Int.ofNat 2900167, Int.negSucc 4996759, Int.ofNat 18132865, Int.negSucc 5657874, Int.negSucc 6274441, Int.ofNat 7262996, Int.negSucc 9743025,
    Int.negSucc 2080194, Int.ofNat 18302691, Int.negSucc 8141, Int.negSucc 19160620, Int.negSucc 2700255, Int.ofNat 9021948, Int.negSucc 938140, Int.negSucc 4701412,
    Int.ofNat 1790495, Int.ofNat 4137921, Int.ofNat 2631418, Int.ofNat 1090905, Int.negSucc 1212218, Int.negSucc 2592369, Int.negSucc 2163378, Int.negSucc 1252624,
    Int.negSucc 30357, Int.ofNat 950348, Int.ofNat 993910, Int.ofNat 694531, Int.ofNat 384135, Int.ofNat 64532, Int.negSucc 76903, Int.negSucc 110906,
    Int.negSucc 105604, Int.negSucc 65128, Int.negSucc 37189, Int.negSucc 17977, Int.negSucc 6895, Int.negSucc 2938, Int.negSucc 753, Int.negSucc 305
],
  [
    Int.negSucc 3524024490934, Int.ofNat 6764810986395, Int.negSucc 5959544149921, Int.ofNat 4759606933819, Int.negSucc 3355687452869, Int.ofNat 1966669619584, Int.negSucc 792603021712, Int.negSucc 31959686481,
    Int.ofNat 467176799808, Int.negSucc 567090609601, Int.ofNat 448605672047, Int.negSucc 244116571683, Int.ofNat 58068750305, Int.ofNat 56002725638, Int.negSucc 93657078094, Int.ofNat 80251848910,
    Int.negSucc 47859723708, Int.ofNat 19211951650, Int.negSucc 3045317004, Int.negSucc 2241686978, Int.ofNat 1993972019, Int.negSucc 586733130, Int.negSucc 148301821, Int.ofNat 182190585,
    Int.negSucc 13731570, Int.negSucc 50637317, Int.ofNat 23329038, Int.ofNat 15976677, Int.negSucc 13609641, Int.negSucc 1338744, Int.ofNat 10694330, Int.negSucc 5419139,
    Int.negSucc 784617, Int.ofNat 5869943, Int.negSucc 5710980, Int.ofNat 5650746, Int.negSucc 5288033, Int.negSucc 4429531, Int.ofNat 4886534, Int.negSucc 14970278,
    Int.ofNat 8694305, Int.ofNat 2263737, Int.negSucc 4984045, Int.ofNat 18574518, Int.negSucc 6245235, Int.negSucc 6257825, Int.ofNat 7455123, Int.negSucc 9947834,
    Int.negSucc 1619638, Int.ofNat 18272530, Int.negSucc 798911, Int.negSucc 19266837, Int.negSucc 2073871, Int.ofNat 9176248, Int.negSucc 1341871, Int.negSucc 4677717,
    Int.ofNat 2075803, Int.ofNat 4144003, Int.ofNat 2541617, Int.ofNat 973898, Int.negSucc 1244844, Int.negSucc 2570274, Int.negSucc 2226094, Int.negSucc 1176636,
    Int.ofNat 64118, Int.ofNat 899751, Int.ofNat 1012389, Int.ofNat 706874, Int.ofNat 338198, Int.ofNat 73949, Int.negSucc 78934, Int.negSucc 120236,
    Int.negSucc 97259, Int.negSucc 67376, Int.negSucc 35958, Int.negSucc 16768, Int.negSucc 7418, Int.negSucc 2349, Int.negSucc 953, Int.negSucc 196
],
  [
    Int.negSucc 3266375506371, Int.ofNat 6397238023559, Int.negSucc 5988663913910, Int.ofNat 5311420150917, Int.negSucc 4399773307993, Int.ofNat 3335647489171, Int.negSucc 2244370273286, Int.ofNat 1265414457457,
    Int.negSucc 510933467121, Int.ofNat 32509515152, Int.ofNat 187925515266, Int.negSucc 220649253706, Int.ofNat 154932043361, Int.negSucc 66975314026, Int.ofNat 1670748065, Int.ofNat 28117880887,
    Int.negSucc 30463046593, Int.ofNat 20185620347, Int.negSucc 9013231447, Int.ofNat 2104441781, Int.ofNat 450061230, Int.negSucc 635310686, Int.ofNat 208923034, Int.ofNat 46827983,
    Int.negSucc 62468780, Int.ofNat 12397735, Int.ofNat 16173701, Int.negSucc 6027970, Int.negSucc 1311070, Int.ofNat 3099072, Int.ofNat 2872542, Int.negSucc 4154817,
    Int.ofNat 2628799, Int.ofNat 3210650, Int.negSucc 6008536, Int.ofNat 6867241, Int.negSucc 5878395, Int.negSucc 4661451, Int.ofNat 4935746, Int.negSucc 14470972,
    Int.ofNat 8714343, Int.ofNat 2065195, Int.negSucc 4314678, Int.ofNat 18387817, Int.negSucc 6996045, Int.negSucc 5758056, Int.ofNat 7437006, Int.negSucc 10432322,
    Int.negSucc 718010, Int.ofNat 18290426, Int.negSucc 2181039, Int.negSucc 19247628, Int.negSucc 1081816, Int.ofNat 9111712, Int.negSucc 1755461, Int.negSucc 4526743,
    Int.ofNat 2308313, Int.ofNat 4153513, Int.ofNat 2453464, Int.ofNat 879091, Int.negSucc 1362552, Int.negSucc 2620090, Int.negSucc 2145093, Int.negSucc 1122485,
    Int.ofNat 93216, Int.ofNat 955058, Int.ofNat 999086, Int.ofNat 676636, Int.ofNat 337261, Int.ofNat 56535, Int.negSucc 84727, Int.negSucc 116609,
    Int.negSucc 99106, Int.negSucc 64558, Int.negSucc 34911, Int.negSucc 16404, Int.negSucc 6796, Int.negSucc 2388, Int.negSucc 819, Int.negSucc 211
],
  [
    Int.ofNat 5016067318785, Int.negSucc 9673947380787, Int.ofNat 8645725312894, Int.negSucc 7084631082305, Int.ofNat 5207964251648, Int.negSucc 3283733724189, Int.ofNat 1579193038864, Int.negSucc 298811523863,
    Int.negSucc 465175373235, Int.ofNat 747232084437, Int.negSucc 680650193761, Int.ofNat 439883325554, Int.negSucc 179288988091, Int.negSucc 7024696521, Int.ofNat 92647448419, Int.negSucc 99545354917,
    Int.ofNat 67901820543, Int.negSucc 31688777115, Int.ofNat 7853981092, Int.ofNat 1761345395, Int.negSucc 2757489219, Int.ofNat 1091370978, Int.ofNat 93084613, Int.negSucc 280481451,
    Int.ofNat 61937197, Int.ofNat 82110378, Int.negSucc 54589794, Int.negSucc 7196847, Int.ofNat 28835310, Int.negSucc 8440648, Int.negSucc 6449782, Int.ofNat 5047089,
    Int.ofNat 3486822, Int.negSucc 2389965, Int.negSucc 3677408, Int.ofNat 8352419, Int.negSucc 8001704, Int.negSucc 4326916, Int.ofNat 5454920, Int.negSucc 14322637,
    Int.ofNat 8661087, Int.ofNat 2164942, Int.negSucc 3561899, Int.ofNat 17907043, Int.negSucc 7767240, Int.negSucc 5063383, Int.ofNat 7255743, Int.negSucc 10954814,
    Int.ofNat 524249, Int.ofNat 18130006, Int.negSucc 3964500, Int.negSucc 19060071, Int.ofNat 154972, Int.ofNat 8962235, Int.negSucc 2252690, Int.negSucc 4317262,
    Int.ofNat 2592134, Int.ofNat 4154471, Int.ofNat 2351564, Int.ofNat 748353, Int.negSucc 1530211, Int.negSucc 2654584, Int.negSucc 2034606, Int.negSucc 1073557,
    Int.ofNat 142322, Int.ofNat 1027886, Int.ofNat 969590, Int.ofNat 642881, Int.ofNat 337646, Int.ofNat 31220, Int.negSucc 90063, Int.negSucc 111548,
    Int.negSucc 102275, Int.negSucc 60355, Int.negSucc 33717, Int.negSucc 16101, Int.negSucc 5831, Int.negSucc 2579, Int.negSucc 579, Int.negSucc 265
],
  [
    Int.ofNat 908070963214, Int.negSucc 1900467547588, Int.ofNat 2111163235369, Int.negSucc 2339768062006, Int.ofNat 2458253379201, Int.negSucc 2372675810793, Int.ofNat 2060182250845, Int.negSucc 1574648822183,
    Int.ofNat 1021195384856, Int.negSucc 513743271237, Int.ofNat 135274202475, Int.ofNat 83292768046, Int.negSucc 160778185818, Int.ofNat 145830992649, Int.negSucc 91980158430, Int.ofNat 38770542124,
    Int.negSucc 4867531352, Int.negSucc 8503289932, Int.ofNat 8890557757, Int.negSucc 4750804273, Int.ofNat 1204691992, Int.ofNat 299984699, Int.negSucc 399956858, Int.ofNat 104693261,
    Int.ofNat 63440631, Int.negSucc 47233863, Int.negSucc 4602597, Int.ofNat 24639043, Int.negSucc 6262900, Int.negSucc 7265641, Int.ofNat 8954231, Int.negSucc 2454228,
    Int.negSucc 499050, Int.ofNat 2467411, Int.negSucc 3326135, Int.ofNat 4931468, Int.negSucc 6908456, Int.negSucc 2685141, Int.ofNat 3429644, Int.negSucc 13537335,
    Int.ofNat 9915205, Int.ofNat 1377106, Int.negSucc 3063359, Int.ofNat 17947519, Int.negSucc 8771731, Int.negSucc 4591670, Int.ofNat 7275447, Int.negSucc 11302621,
    Int.ofNat 1754005, Int.ofNat 17703014, Int.negSucc 5872852, Int.negSucc 18786572, Int.ofNat 1585499, Int.ofNat 8870082, Int.negSucc 2977109, Int.negSucc 4083795,
    Int.ofNat 3062680, Int.ofNat 4131910, Int.ofNat 2164729, Int.ofNat 535830, Int.negSucc 1643738, Int.negSucc 2642779, Int.negSucc 2031586, Int.negSucc 952060,
    Int.ofNat 270260, Int.ofNat 1008652, Int.ofNat 968888, Int.ofNat 635225, Int.ofNat 287767, Int.ofNat 26795, Int.negSucc 93762, Int.negSucc 118782,
    Int.negSucc 94753, Int.negSucc 60072, Int.negSucc 31994, Int.negSucc 14440, Int.negSucc 5988, Int.negSucc 2012, Int.negSucc 686, Int.negSucc 173
],
  [
    Int.negSucc 5066661149776, Int.ofNat 9816443512287, Int.negSucc 8894862242370, Int.ofNat 7461586568179, Int.negSucc 5682245202643, Int.ofNat 3787104117781, Int.negSucc 2033349506857, Int.ofNat 643599373515,
    Int.ofNat 254544011311, Int.negSucc 659076982904, Int.ofNat 678834489644, Int.negSucc 481336921990, Int.ofNat 228677486771, Int.negSucc 30025104388, Int.negSucc 73700655099, Int.ofNat 95066639816,
    Int.negSucc 71043601290, Int.ofNat 36609928258, Int.negSucc 11487297047, Int.negSucc 93844356, Int.ofNat 2439133743, Int.negSucc 1293907907, Int.ofNat 109776374, Int.ofNat 234313409,
    Int.negSucc 102369516, Int.negSucc 29964443, Int.ofNat 44087398, Int.ofNat 931676, Int.negSucc 16594015, Int.ofNat 6686799, Int.ofNat 7484609, Int.negSucc 8176265,
    Int.ofNat 2761404, Int.ofNat 2966891, Int.negSucc 4543672, Int.ofNat 4321934, Int.negSucc 6269012, Int.negSucc 2304634, Int.ofNat 2138183, Int.negSucc 12087584,
    Int.ofNat 10403754, Int.ofNat 636557, Int.negSucc 1976589, Int.ofNat 17456881, Int.negSucc 9922846, Int.negSucc 3711534, Int.ofNat 7125572, Int.negSucc 11726216,
    Int.ofNat 3306224, Int.ofNat 17022836, Int.negSucc 8183660, Int.negSucc 18191772, Int.ofNat 3285045, Int.ofNat 8532347, Int.negSucc 3764268, Int.negSucc 3685372,
    Int.ofNat 3548592, Int.ofNat 4047981, Int.ofNat 1956439, Int.ofNat 323101, Int.negSucc 1800773, Int.negSucc 2651095, Int.negSucc 1960543, Int.negSucc 819847,
    Int.ofNat 376180, Int.ofNat 1022221, Int.ofNat 958752, Int.ofNat 605374, Int.ofNat 249989, Int.ofNat 15586, Int.negSucc 101142, Int.negSucc 120572,
    Int.negSucc 89810, Int.negSucc 58555, Int.negSucc 29681, Int.negSucc 13241, Int.negSucc 5674, Int.negSucc 1650, Int.negSucc 694, Int.negSucc 113
]
]

private def st_HH_ccc5_p1 : List (List Int) := [
  [
    Int.ofNat 543574156287, Int.negSucc 915132801534, Int.ofNat 445582469706, Int.ofNat 195885600322, Int.negSucc 842117698547, Int.ofNat 1334072364539, Int.negSucc 1566733491719, Int.ofNat 1515825103470,
    Int.negSucc 1236658837441, Int.ofNat 836674344946, Int.negSucc 433926962397, Int.ofNat 118360913434, Int.ofNat 69607911994, Int.negSucc 138316702271, Int.ofNat 126743380473, Int.negSucc 80874415565,
    Int.ofNat 35364724240, Int.negSucc 6515094410, Int.negSucc 4835201354, Int.ofNat 5434319433, Int.negSucc 2524711056, Int.ofNat 241570687, Int.ofNat 471713438, Int.negSucc 276162818,
    Int.negSucc 15394343, Int.ofNat 102419642, Int.negSucc 37251572, Int.negSucc 18493554, Int.ofNat 24536072, Int.negSucc 1609675, Int.negSucc 8090856, Int.ofNat 2210095,
    Int.ofNat 6100033, Int.negSucc 4670060, Int.negSucc 2293236, Int.ofNat 6313005, Int.negSucc 8525657, Int.negSucc 2055690, Int.ofNat 2417936, Int.negSucc 10892528,
    Int.ofNat 9970833, Int.ofNat 563614, Int.negSucc 474066, Int.ofNat 16043987, Int.negSucc 10861826, Int.negSucc 2372259, Int.ofNat 6554267, Int.negSucc 12080149,
    Int.ofNat 5239161, Int.ofNat 15933155, Int.negSucc 10894065, Int.negSucc 17096666, Int.ofNat 5203076, Int.ofNat 7798248, Int.negSucc 4481241, Int.negSucc 3088852,
    Int.ofNat 3944663, Int.ofNat 3930289, Int.ofNat 1743836, Int.ofNat 111668, Int.negSucc 2022874, Int.negSucc 2685346, Int.negSucc 1759627, Int.negSucc 714925,
    Int.ofNat 431892, Int.ofNat 1120337, Int.ofNat 909467, Int.ofNat 542063, Int.ofNat 252146, Int.negSucc 20358, Int.negSucc 109041, Int.negSucc 110763,
    Int.negSucc 94081, Int.negSucc 52084, Int.negSucc 27841, Int.negSucc 12821, Int.negSucc 4341, Int.negSucc 1919, Int.negSucc 380, Int.negSucc 184
],
  [
    Int.ofNat 4954492449891, Int.negSucc 9626133427950, Int.ofNat 8800604649848, Int.negSucc 7507007867660, Int.ofNat 5880709241159, Int.negSucc 4114710805098, Int.ofNat 2432065646539, Int.negSucc 1036834450932,
    Int.ofNat 61675908130, Int.ofNat 464017828472, Int.negSucc 610634168501, Int.ofNat 511557100834, Int.negSucc 311250987523, Int.ofNat 120762095144, Int.ofNat 3251006452, Int.negSucc 54123965910,
    Int.ofNat 54592964381, Int.negSucc 34072784565, Int.ofNat 13626027761, Int.negSucc 1824972139, Int.negSucc 1895655624, Int.ofNat 1518444377, Int.negSucc 368642381, Int.negSucc 176082195,
    Int.ofNat 162820342, Int.negSucc 1146965, Int.negSucc 54448888, Int.ofNat 27087236, Int.ofNat 11194382, Int.negSucc 14521618, Int.ofNat 3063182, Int.ofNat 3034459,
    Int.ofNat 726611, Int.negSucc 3705954, Int.ofNat 697050, Int.ofNat 3139958, Int.negSucc 8819190, Int.ofNat 156654, Int.ofNat 591585, Int.negSucc 9467881,
    Int.ofNat 10646977, Int.ofNat 27127, Int.ofNat 616620, Int.ofNat 14732284, Int.negSucc 11624501, Int.negSucc 1227700, Int.ofNat 5940635, Int.negSucc 11958787,
    Int.ofNat 7118372, Int.ofNat 14145378, Int.negSucc 13499836, Int.negSucc 15533794, Int.ofNat 7079960, Int.ofNat 6967941, Int.negSucc 5290277, Int.negSucc 2431059,
    Int.ofNat 4480945, Int.ofNat 3746337, Int.ofNat 1457426, Int.negSucc 187340, Int.negSucc 2201028, Int.negSucc 2611919, Int.negSucc 1667811, Int.negSucc 569944,
    Int.ofNat 591889, Int.ofNat 1112506, Int.ofNat 870723, Int.ofNat 520199, Int.ofNat 199986, Int.negSucc 36234, Int.negSucc 110478, Int.negSucc 114873,
    Int.negSucc 87167, Int.negSucc 49360, Int.negSucc 25788, Int.negSucc 11098, Int.negSucc 4107, Int.negSucc 1528, Int.negSucc 371, Int.negSucc 138
],
  [
    Int.negSucc 2148468082340, Int.ofNat 3992154446995, Int.negSucc 3142615920809, Int.ofNat 1928235365265, Int.negSucc 602479202420, Int.negSucc 569581093718, Int.ofNat 1378974454594, Int.negSucc 1725921718936,
    Int.ofNat 1638672626081, Int.negSucc 1250297409127, Int.ofNat 742548216046, Int.negSucc 280786374600, Int.negSucc 33873093145, Int.ofNat 178772133887, Int.negSucc 191790531352, Int.ofNat 136256501262,
    Int.negSucc 68368053994, Int.ofNat 19719652967, Int.ofNat 2851998219, Int.negSucc 7136187238, Int.ofNat 4024060349, Int.negSucc 694814609, Int.negSucc 581044062, Int.ofNat 438986036,
    Int.negSucc 18741143, Int.negSucc 122226903, Int.ofNat 54405779, Int.ofNat 29957313, Int.negSucc 34179903, Int.ofNat 3270869, Int.ofNat 15279665, Int.negSucc 10260625,
    Int.ofNat 800754, Int.ofNat 1611795, Int.negSucc 840734, Int.negSucc 565983, Int.negSucc 6413858, Int.ofNat 1491074, Int.negSucc 2356574, Int.negSucc 6574288,
    Int.ofNat 11170408, Int.negSucc 1156369, Int.ofNat 2103197, Int.ofNat 13126342, Int.negSucc 12386226, Int.ofNat 70633, Int.ofNat 5266838, Int.negSucc 11533033,
    Int.ofNat 8871563, Int.ofNat 11800533, Int.negSucc 16003034, Int.negSucc 13462715, Int.ofNat 8983861, Int.ofNat 5798379, Int.negSucc 6102869, Int.negSucc 1529385,
    Int.ofNat 5009676, Int.ofNat 3448792, Int.ofNat 1110732, Int.negSucc 497719, Int.negSucc 2329606, Int.negSucc 2553559, Int.negSucc 1568749, Int.negSucc 355197,
    Int.ofNat 727821, Int.ofNat 1078896, Int.ofNat 853282, Int.ofNat 479738, Int.ofNat 140431, Int.negSucc 41762, Int.negSucc 117114, Int.negSucc 117840,
    Int.negSucc 77623, Int.negSucc 48102, Int.negSucc 22889, Int.negSucc 9356, Int.negSucc 4097, Int.negSucc 935, Int.negSucc 487, Int.negSucc 37
],
  [
    Int.negSucc 4117797763081, Int.ofNat 8086298727175, Int.negSucc 7626277416771, Int.ofNat 6835926145049, Int.negSucc 5727445036576, Int.ofNat 4379575475509, Int.negSucc 2942660338179, Int.ofNat 1605599408150,
    Int.negSucc 538936170376, Int.negSucc 158654170136, Int.ofNat 485040931155, Int.negSucc 521565848308, Int.ofNat 391814448775, Int.negSucc 214131853150, Int.ofNat 68071180370, Int.ofNat 15135214678,
    Int.negSucc 41725112079, Int.ofNat 35176586504, Int.negSucc 18529428391, Int.ofNat 5327998307, Int.ofNat 752927599, Int.negSucc 1718837234, Int.ofNat 797880334, Int.ofNat 18881108,
    Int.negSucc 220417711, Int.ofNat 101688110, Int.ofNat 25699354, Int.negSucc 41771782, Int.ofNat 9107575, Int.ofNat 14413536, Int.negSucc 9409593, Int.negSucc 4006107,
    Int.ofNat 9795732, Int.negSucc 6848515, Int.negSucc 706859, Int.ofNat 2002544, Int.negSucc 7587294, Int.ofNat 1050715, Int.negSucc 2468134, Int.negSucc 3513733,
    Int.ofNat 9674419, Int.negSucc 1325623, Int.ofNat 4295867, Int.ofNat 10020223, Int.negSucc 12613775, Int.ofNat 1973472, Int.ofNat 3984499, Int.negSucc 10851287,
    Int.ofNat 10816047, Int.ofNat 8773009, Int.negSucc 18504822, Int.negSucc 10565447, Int.ofNat 10740164, Int.ofNat 4054726, Int.negSucc 6596000, Int.negSucc 375019,
    Int.ofNat 5325131, Int.ofNat 3055528, Int.ofNat 788305, Int.negSucc 767862, Int.negSucc 2542139, Int.negSucc 2495065, Int.negSucc 1300264, Int.negSucc 203310,
    Int.ofNat 800562, Int.ofNat 1140457, Int.ofNat 780865, Int.ofNat 406509, Int.ofNat 129093, Int.negSucc 74330, Int.negSucc 122872, Int.negSucc 107375,
    Int.negSucc 78437, Int.negSucc 41703, Int.negSucc 20415, Int.negSucc 8786, Int.negSucc 2896, Int.negSucc 1110, Int.negSucc 241, Int.negSucc 86
],
  [
    Int.ofNat 3480240000755, Int.negSucc 6587769018043, Int.ofNat 5538273185232, Int.negSucc 4005219190516, Int.ofNat 2268319401041, Int.negSucc 633760496694, Int.negSucc 637019855386, Int.ofNat 1389760807492,
    Int.negSucc 1609282433004, Int.ofNat 1407384533245, Int.negSucc 971469744399, Int.ofNat 495036772961, Int.negSucc 118704112354, Int.negSucc 97590654663, Int.ofNat 166564476592, Int.negSucc 142118159125,
    Int.ofNat 83565702226, Int.negSucc 31767742578, Int.ofNat 2555638639, Int.ofNat 6556602736, Int.negSucc 5196812924, Int.ofNat 1635797505, Int.ofNat 374960092, Int.negSucc 615553437,
    Int.ofNat 190772101, Int.ofNat 108939519, Int.negSucc 112950223, Int.ofNat 16529287, Int.ofNat 35375268, Int.negSucc 20122151, Int.negSucc 5340165, Int.ofNat 9293504,
    Int.ofNat 2073283, Int.negSucc 10758850, Int.ofNat 5494986, Int.negSucc 846123, Int.negSucc 9201049, Int.ofNat 3683455, Int.negSucc 3742209, Int.negSucc 1161886,
    Int.ofNat 8988835, Int.negSucc 1277208, Int.ofNat 5728449, Int.ofNat 6569236, Int.negSucc 11985867, Int.ofNat 3561353, Int.ofNat 2409076, Int.negSucc 9310103,
    Int.ofNat 12311862, Int.ofNat 4831772, Int.negSucc 20284874, Int.negSucc 7011764, Int.ofNat 12016863, Int.ofNat 2057585, Int.negSucc 6857909, Int.ofNat 896471,
    Int.ofNat 5560448, Int.ofNat 2589692, Int.ofNat 426564, Int.negSucc 1107640, Int.negSucc 2684849, Int.negSucc 2343381, Int.negSucc 1089559, Int.negSucc 26259,
    Int.ofNat 920133, Int.ofNat 1134965, Int.ofNat 706234, Int.ofNat 354153, Int.ofNat 93549, Int.negSucc 98301, Int.negSucc 122706, Int.negSucc 102755,
    Int.negSucc 74673, Int.negSucc 36155, Int.negSucc 18380, Int.negSucc 7545, Int.negSucc 2204, Int.negSucc 1063, Int.negSucc 94, Int.negSucc 108
],
  [
    Int.ofNat 2737380123530, Int.negSucc 5453992389597, Int.ofNat 5364514288697, Int.negSucc 5139189133791, Int.ofNat 4707264326511, Int.negSucc 4036330751000, Int.ofNat 3160098571749, Int.negSucc 2178880461575,
    Int.ofNat 1231388144489, Int.negSucc 450174306082, Int.negSucc 80278078531, Int.ofNat 345079324792, Int.negSucc 393225290175, Int.ofNat 309970031840, Int.negSucc 182172017409, Int.ofNat 71581602226,
    Int.negSucc 5034313554, Int.negSucc 19505797084, Int.ofNat 18482056901, Int.negSucc 9019932112, Int.ofNat 1429669751, Int.ofNat 1503432435, Int.negSucc 1300900568, Int.ofNat 308496114,
    Int.ofNat 229993029, Int.negSucc 207873423, Int.ofNat 22178430, Int.ofNat 70163392, Int.negSucc 41889641, Int.negSucc 6503733, Int.ofNat 21093419, Int.negSucc 8401680,
    Int.negSucc 2090965, Int.negSucc 1690666, Int.ofNat 4105906, Int.negSucc 6925174, Int.negSucc 5362597, Int.ofNat 5556072, Int.negSucc 7395490, Int.ofNat 3059261,
    Int.ofNat 8542530, Int.negSucc 2218870, Int.ofNat 7126675, Int.ofNat 3150002, Int.negSucc 11019216, Int.ofNat 4841462, Int.ofNat 948657, Int.negSucc 7136289,
    Int.ofNat 13025888, Int.ofNat 272831, Int.negSucc 21075464, Int.negSucc 2965562, Int.ofNat 12662486, Int.negSucc 115087, Int.negSucc 6847819, Int.ofNat 2270817,
    Int.ofNat 5724971, Int.ofNat 1992750, Int.ofNat 7719, Int.negSucc 1452398, Int.negSucc 2740841, Int.negSucc 2128672, Int.negSucc 939902, Int.ofNat 201182,
    Int.ofNat 1071466, Int.ofNat 1037709, Int.ofNat 653505, Int.ofNat 322204, Int.ofNat 19655, Int.negSucc 98701, Int.negSucc 120666, Int.negSucc 107354,
    Int.negSucc 61240, Int.negSucc 34877, Int.negSucc 15739, Int.negSucc 5502, Int.negSucc 2527, Int.negSucc 400, Int.negSucc 274, Int.negSucc 1
],
  [
    Int.negSucc 3840755360163, Int.ofNat 7361346303841, Int.negSucc 6441353944135, Int.ofNat 5043607136145, Int.negSucc 3367274846729, Int.ofNat 1665349552424, Int.negSucc 196268333320, Int.negSucc 839827018209,
    Int.ofNat 1355108270313, Int.negSucc 1393052726041, Int.ofNat 1101463667739, Int.negSucc 671637114512, Int.ofNat 271067420393, Int.ofNat 1740990928, Int.negSucc 126516773278, Int.ofNat 139105415026,
    Int.negSucc 96091274010, Int.ofNat 44929627417, Int.negSucc 10279431014, Int.negSucc 4103785875, Int.ofNat 5478629686, Int.negSucc 2443322202, Int.ofNat 28138730, Int.ofNat 640042798,
    Int.negSucc 333693130, Int.negSucc 22004137, Int.ofNat 115571889, Int.negSucc 40910290, Int.negSucc 22881527, Int.ofNat 27688835, Int.negSucc 2901164, Int.negSucc 11258091,
    Int.ofNat 9498202, Int.negSucc 6873323, Int.ofNat 1523153, Int.negSucc 5352405, Int.negSucc 4212161, Int.ofNat 4684768, Int.negSucc 8035837, Int.ofNat 7652055,
    Int.ofNat 5868589, Int.negSucc 2274199, Int.ofNat 8997608, Int.negSucc 1514289, Int.negSucc 9253564, Int.ofNat 6366387, Int.negSucc 919096, Int.negSucc 4543740,
    Int.ofNat 13143618, Int.negSucc 4654990, Int.negSucc 20900211, Int.ofNat 1536710, Int.ofNat 12612436, Int.negSucc 2661500, Int.negSucc 6277037, Int.ofNat 3847357,
    Int.ofNat 5506871, Int.ofNat 1288364, Int.negSucc 360898, Int.negSucc 1734788, Int.negSucc 2783595, Int.negSucc 1951977, Int.negSucc 653302, Int.ofNat 423477,
    Int.ofNat 1102553, Int.ofNat 1011893, Int.ofNat 586633, Int.ofNat 237235, Int.negSucc 3632, Int.negSucc 112926, Int.negSucc 125843, Int.negSucc 95575,
    Int.negSucc 57585, Int.negSucc 30199, Int.negSucc 12783, Int.negSucc 4971, Int.negSucc 1746, Int.negSucc 402, Int.negSucc 176, Int.negSucc 3
],
  [
    Int.negSucc 1084620133062, Int.ofNat 2306109898454, Int.negSucc 2657987932636, Int.ofNat 3071018294457, Int.negSucc 3354862331979, Int.ofNat 3354446327059, Int.negSucc 3007102387080, Int.ofNat 2362801364852,
    Int.negSucc 1561260333457, Int.ofNat 777156480664, Int.negSucc 158087845158, Int.negSucc 219509362856, Int.ofNat 361044334684, Int.negSucc 332622487718, Int.ofNat 222698733753, Int.negSucc 106219068924,
    Int.ofNat 24972406698, Int.ofNat 12616359825, Int.negSucc 18849875011, Int.ofNat 11424018868, Int.negSucc 3125785928, Int.negSucc 1019871131, Int.ofNat 1505473492, Int.negSucc 582265555,
    Int.negSucc 127606810, Int.ofNat 255906422, Int.negSucc 88044834, Int.negSucc 41444195, Int.ofNat 51589061, Int.negSucc 5507659, Int.negSucc 17924512, Int.ofNat 9307138,
    Int.ofNat 6784092, Int.negSucc 15840780, Int.ofNat 6788127, Int.negSucc 5200902, Int.negSucc 6019615, Int.ofNat 5740363, Int.negSucc 7602935, Int.ofNat 10787376,
    Int.ofNat 2893899, Int.negSucc 1301549, Int.ofNat 10026152, Int.negSucc 6692925, Int.negSucc 6256412, Int.ofNat 7408240, Int.negSucc 3048264, Int.negSucc 1277179,
    Int.ofNat 12372051, Int.negSucc 9855557, Int.negSucc 19344931, Int.ofNat 6285018, Int.ofNat 11463294, Int.negSucc 5211512, Int.negSucc 4996384, Int.ofNat 5292923,
    Int.ofNat 4950316, Int.ofNat 577860, Int.negSucc 687861, Int.negSucc 2001838, Int.negSucc 2825653, Int.negSucc 1676087, Int.negSucc 315738, Int.ofNat 558043,
    Int.ofNat 1143688, Int.ofNat 997042, Int.ofNat 466689, Int.ofNat 172690, Int.negSucc 15834, Int.negSucc 140847, Int.negSucc 119256, Int.negSucc 83935,
    Int.negSucc 56544, Int.negSucc 22925, Int.negSucc 11211, Int.negSucc 4363, Int.negSucc 803, Int.negSucc 664, Int.ofNat 59, Int.negSucc 78
]
]

private def st_HH_ccc5_p2 : List (List Int) := [
  [
    Int.ofNat 3769115296348, Int.negSucc 7260747494762, Int.ofNat 6461505057014, Int.negSucc 5240042003914, Int.ofNat 3757458173973, Int.negSucc 2218649047040, Int.ofNat 836610199254, Int.ofNat 214647793763,
    Int.negSucc 842616582606, Int.ofNat 1055680054952, Int.negSucc 950163118302, Int.ofNat 669879773783, Int.negSucc 355912916230, Int.ofNat 106835375775, Int.ofNat 37127762890, Int.negSucc 85491219016,
    Int.ofNat 74256639571, Int.negSucc 41734815646, Int.ofNat 13406343851, Int.ofNat 1469594938, Int.negSucc 4921175324, Int.ofNat 3005404017, Int.negSucc 537488023, Int.negSucc 555799533,
    Int.ofNat 491972980, Int.negSucc 93101173, Int.negSucc 114874434, Int.ofNat 96036128, Int.negSucc 6231039, Int.negSucc 31230975, Int.ofNat 17999717, Int.ofNat 3804493,
    Int.negSucc 7120488, Int.negSucc 7600824, Int.ofNat 9599638, Int.negSucc 12241064, Int.negSucc 3327801, Int.ofNat 8608645, Int.negSucc 9906331, Int.ofNat 13851213,
    Int.ofNat 1408088, Int.negSucc 1023667, Int.ofNat 9721404, Int.negSucc 10855905, Int.negSucc 2556314, Int.ofNat 7298558, Int.negSucc 4716261, Int.ofNat 2661990,
    Int.ofNat 10047891, Int.negSucc 14856489, Int.negSucc 15820962, Int.ofNat 10533482, Int.ofNat 9123343, Int.negSucc 7199158, Int.negSucc 3304427, Int.ofNat 6467673,
    Int.ofNat 4241458, Int.negSucc 150813, Int.negSucc 1036687, Int.negSucc 2317112, Int.negSucc 2670069, Int.negSucc 1300380, Int.negSucc 160908, Int.ofNat 773905,
    Int.ofNat 1235494, Int.ofNat 827028, Int.ofNat 401032, Int.ofNat 144009, Int.negSucc 84847, Int.negSucc 131765, Int.negSucc 110937, Int.negSucc 85804,
    Int.negSucc 42928, Int.negSucc 21400, Int.negSucc 9231, Int.negSucc 2617, Int.negSucc 1205, Int.negSucc 153, Int.negSucc 93, Int.negSucc 4
],
  [
    Int.negSucc 43943345171, Int.negSucc 91510174614, Int.ofNat 581677808144, Int.negSucc 1250164776202, Int.ofNat 1913374965348, Int.negSucc 2386513365875, Int.ofNat 2537749960956, Int.negSucc 2329017785242,
    Int.ofNat 1826216925117, Int.negSucc 1172754189789, Int.ofNat 535918221823, Int.negSucc 49035134246, Int.negSucc 226514683163, Int.ofNat 305797446426, Int.negSucc 255085013988, Int.ofNat 153528834483,
    Int.negSucc 61259132797, Int.ofNat 5693566987, Int.ofNat 13947413363, Int.negSucc 12410739886, Int.ofNat 4810957218, Int.ofNat 443609842, Int.negSucc 1737413449, Int.ofNat 913514493,
    Int.ofNat 36719156, Int.negSucc 324909958, Int.ofNat 161331423, Int.ofNat 37026846, Int.negSucc 78396766, Int.ofNat 25932092, Int.ofNat 20429806, Int.negSucc 21143897,
    Int.ofNat 2510758, Int.negSucc 1019665, Int.ofNat 1561135, Int.negSucc 12890689, Int.ofNat 2135486, Int.ofNat 6911383, Int.negSucc 10981674, Int.ofNat 18311204,
    Int.negSucc 1665308, Int.negSucc 1120963, Int.ofNat 9781981, Int.negSucc 14668898, Int.ofNat 1193261, Int.ofNat 6823178, Int.negSucc 5865575, Int.ofNat 6243040,
    Int.ofNat 6526212, Int.negSucc 18595655, Int.negSucc 10917108, Int.ofNat 13890524, Int.ofNat 5883341, Int.negSucc 8747763, Int.negSucc 1003223, Int.ofNat 7391282,
    Int.ofNat 3137032, Int.negSucc 884301, Int.negSucc 1334623, Int.negSucc 2474163, Int.negSucc 2474540, Int.negSucc 1004983, Int.ofNat 124906, Int.ofNat 966724,
    Int.ofNat 1190519, Int.ofNat 720406, Int.ofNat 334084, Int.ofNat 74147, Int.negSucc 113362, Int.negSucc 127370, Int.negSucc 109286, Int.negSucc 76740,
    Int.negSucc 34786, Int.negSucc 19110, Int.negSucc 6660, Int.negSucc 1956, Int.negSucc 1080, Int.ofNat 77, Int.negSucc 165, Int.ofNat 44
],
  [
    Int.negSucc 2973598454092, Int.ofNat 5817173784812, Int.negSucc 5419855167666, Int.ofNat 4746418063624, Int.negSucc 3816783436185, Int.ofNat 2706127025703, Int.negSucc 1547619975344, Int.ofNat 504007853982,
    Int.ofNat 281014159107, Int.negSucc 729210537476, Int.ofNat 849769608254, Int.negSucc 727551665015, Int.ofNat 484830394034, Int.negSucc 235739573886, Int.ofNat 53250894803, Int.ofNat 40450776990,
    Int.negSucc 62107053501, Int.ofNat 45148121667, Int.negSucc 19617370571, Int.ofNat 2062621729, Int.ofNat 4312610156, Int.negSucc 3621349864, Int.ofNat 1058775342, Int.ofNat 494345873,
    Int.negSucc 654528787, Int.ofNat 219676756, Int.ofNat 106475802, Int.negSucc 136989907, Int.ofNat 34421295, Int.ofNat 37898882, Int.negSucc 32171365, Int.negSucc 716156,
    Int.ofNat 15386502, Int.negSucc 16689695, Int.ofNat 2018162, Int.negSucc 5589348, Int.negSucc 330550, Int.ofNat 4802797, Int.negSucc 7035095, Int.ofNat 19574739,
    Int.negSucc 6113612, Int.ofNat 850519, Int.ofNat 8954120, Int.negSucc 18492290, Int.ofNat 5711759, Int.ofNat 5856648, Int.negSucc 7024489, Int.ofNat 9494801,
    Int.ofNat 2322045, Int.negSucc 20947988, Int.negSucc 4808634, Int.ofNat 16007192, Int.ofNat 1728682, Int.negSucc 9407951, Int.ofNat 1853245, Int.ofNat 7736110,
    Int.ofNat 1651922, Int.negSucc 1461573, Int.negSucc 1495868, Int.negSucc 2606214, Int.negSucc 2265631, Int.negSucc 632618, Int.ofNat 452060, Int.ofNat 1052021,
    Int.ofNat 1108899, Int.ofNat 659216, Int.ofNat 226909, Int.ofNat 2659, Int.negSucc 105434, Int.negSucc 141644, Int.negSucc 102834, Int.negSucc 59271,
    Int.negSucc 35412, Int.negSucc 12709, Int.negSucc 5173, Int.negSucc 2175, Int.negSucc 67, Int.negSucc 346, Int.ofNat 78, Int.negSucc 41
],
  [
    Int.ofNat 1121867906837, Int.negSucc 1998912519465, Int.ofNat 1320403617944, Int.negSucc 363638570238, Int.negSucc 652837866549, Int.ofNat 1501949576289, Int.negSucc 2008705181034, Int.ofNat 2097954186795,
    Int.negSucc 1811209358500, Int.ofNat 1284204002478, Int.negSucc 693575557049, Int.ofNat 194765597871, Int.ofNat 123285885658, Int.negSucc 250737217368, Int.ofNat 237446958515, Int.negSucc 156514830545,
    Int.ofNat 70338474372, Int.negSucc 12589719724, Int.negSucc 11382169794, Int.ofNat 12794567472, Int.negSucc 5973577652, Int.ofNat 217742602, Int.ofNat 1759172554, Int.negSucc 1209059569,
    Int.ofNat 162391695, Int.ofNat 323958501, Int.negSucc 250246410, Int.ofNat 27232226, Int.ofNat 80610830, Int.negSucc 52828822, Int.negSucc 2517899, Int.ofNat 21906720,
    Int.negSucc 10156947, Int.negSucc 13486646, Int.ofNat 11290890, Int.negSucc 11159392, Int.negSucc 859770, Int.ofNat 8501959, Int.negSucc 6551120, Int.ofNat 18064747,
    Int.negSucc 7058766, Int.ofNat 2063018, Int.ofNat 5851033, Int.negSucc 19559082, Int.ofNat 10125034, Int.ofNat 3217373, Int.negSucc 7054479, Int.ofNat 12270660,
    Int.negSucc 3010477, Int.negSucc 21166399, Int.ofNat 2395463, Int.ofNat 16062570, Int.negSucc 2945433, Int.negSucc 8610490, Int.ofNat 4758846, Int.ofNat 7233600,
    Int.ofNat 157863, Int.negSucc 1826227, Int.negSucc 1697699, Int.negSucc 2703454, Int.negSucc 1885036, Int.negSucc 210549, Int.ofNat 638365, Int.ofNat 1132222,
    Int.ofNat 1069242, Int.ofNat 501303, Int.ofNat 140090, Int.negSucc 18120, Int.negSucc 138570, Int.negSucc 135668, Int.negSucc 86428, Int.negSucc 56764,
    Int.negSucc 26517, Int.negSucc 9848, Int.negSucc 4537, Int.negSucc 993, Int.negSucc 283, Int.negSucc 150, Int.ofNat 42, Int.negSucc 30
],
  [
    Int.ofNat 2104037657354, Int.negSucc 4171296138293, Int.ofNat 4040433818935, Int.negSucc 3766811329305, Int.ofNat 3305696373142, Int.negSucc 2651515191817, Int.ofNat 1857797382465, Int.negSucc 1030725185967,
    Int.ofNat 297653666774, Int.ofNat 235567650575, Int.negSucc 519325278402, Int.ofNat 571931869427, Int.negSucc 464727657264, Int.ofNat 289654039398, Int.negSucc 125261051521, Int.ofNat 15595975347,
    Int.ofNat 32308415586, Int.negSucc 36083691235, Int.ofNat 20671903262, Int.negSucc 4972007939, Int.negSucc 3002427506, Int.ofNat 3878070872, Int.negSucc 1697446761, Int.negSucc 222622139,
    Int.ofNat 772575026, Int.negSucc 420333581, Int.negSucc 27796717, Int.ofNat 181018577, Int.negSucc 94385623, Int.negSucc 17665843, Int.ofNat 50539766, Int.negSucc 21636801,
    Int.negSucc 11481856, Int.ofNat 7389347, Int.ofNat 291850, Int.negSucc 13817531, Int.ofNat 7015301, Int.ofNat 6602248, Int.negSucc 7162400, Int.ofNat 18364185,
    Int.negSucc 8044993, Int.ofNat 1565618, Int.ofNat 3220187, Int.negSucc 18289599, Int.ofNat 12754453, Int.ofNat 219343, Int.negSucc 5832696, Int.ofNat 13282205,
    Int.negSucc 8454404, Int.negSucc 18516000, Int.ofNat 9504341, Int.ofNat 13716591, Int.negSucc 7294853, Int.negSucc 6356048, Int.ofNat 7270298, Int.ofNat 6009480,
    Int.negSucc 1271983, Int.negSucc 2060514, Int.negSucc 1851962, Int.negSucc 2689949, Int.negSucc 1396482, Int.ofNat 173358, Int.ofNat 755427, Int.ofNat 1233006,
    Int.ofNat 970860, Int.ofNat 306255, Int.ofNat 109449, Int.negSucc 50754, Int.negSucc 177159, Int.negSucc 106676, Int.negSucc 80172, Int.negSucc 53474,
    Int.negSucc 14550, Int.negSucc 10730, Int.negSucc 2590, Int.negSucc 196, Int.negSucc 769, Int.ofNat 295, Int.negSucc 162, Int.ofNat 58
],
  [
    Int.negSucc 1500831598167, Int.ofNat 2805198897438, Int.negSucc 2248507022374, Int.ofNat 1426627730628, Int.negSucc 485253171522, Int.negSucc 404208744886, Int.ofNat 1082580211732, Int.negSucc 1444604601271,
    Int.ofNat 1468344121309, Int.negSucc 1218080590663, Int.ofNat 817411428671, Int.negSucc 403280689603, Int.ofNat 80807343227, Int.ofNat 102869457097, Int.negSucc 157923790451, Int.ofNat 130177201244,
    Int.negSucc 72333266065, Int.ofNat 22303618302, Int.ofNat 4579583399, Int.negSucc 10838704937, Int.ofNat 6671490994, Int.negSucc 1154779617, Int.negSucc 1544771526, Int.ofNat 1497138355,
    Int.negSucc 444920891, Int.negSucc 271995716, Int.ofNat 347575808, Int.negSucc 111918296, Int.negSucc 66838753, Int.ofNat 84643026, Int.negSucc 19796628, Int.negSucc 26596516,
    Int.ofNat 20788649, Int.negSucc 6337531, Int.negSucc 8219115, Int.negSucc 297651, Int.ofNat 5598417, Int.ofNat 1345019, Int.negSucc 1396691, Int.ofNat 15549890,
    Int.negSucc 10522080, Int.ofNat 2566325, Int.ofNat 818071, Int.negSucc 16134907, Int.ofNat 14166138, Int.negSucc 2489125, Int.negSucc 4235304, Int.ofNat 12293906,
    Int.negSucc 12761197, Int.negSucc 13014100, Int.ofNat 15090025, Int.ofNat 9261864, Int.negSucc 10469203, Int.negSucc 3075783, Int.ofNat 9248157, Int.ofNat 4129519,
    Int.negSucc 2697237, Int.negSucc 2041981, Int.negSucc 1944587, Int.negSucc 2483880, Int.negSucc 924749, Int.ofNat 419226, Int.ofNat 1031274, Int.ofNat 1217091,
    Int.ofNat 722974, Int.ofNat 268770, Int.ofNat 40629, Int.negSucc 127587, Int.negSucc 138596, Int.negSucc 109473, Int.negSucc 76420, Int.negSucc 33167,
    Int.negSucc 17154, Int.negSucc 6220, Int.negSucc 1288, Int.negSucc 956, Int.ofNat 101, Int.negSucc 101, Int.ofNat 15, Int.negSucc 2
],
  [
    Int.negSucc 1136724106186, Int.ofNat 2322156110351, Int.negSucc 2439605195162, Int.ofNat 2549847835100, Int.negSucc 2557205881497, Int.ofNat 2383222654604, Int.negSucc 2000260797940, Int.ofNat 1447957420257,
    Int.negSucc 823733047255, Int.ofNat 249488047404, Int.ofNat 171972876071, Int.negSucc 391396387246, Int.ofNat 423650053394, Int.negSucc 331593004142, Int.ofNat 193920397484, Int.negSucc 73687762067,
    Int.ofNat 1403999532, Int.ofNat 23686431746, Int.negSucc 19887550597, Int.ofNat 7385065936, Int.ofNat 1501270398, Int.negSucc 3826255877, Int.ofNat 2198145228, Int.negSucc 82676353,
    Int.negSucc 804477555, Int.ofNat 579213771, Int.negSucc 64390584, Int.negSucc 187920432, Int.ofNat 143136123, Int.negSucc 10511107, Int.negSucc 51273121, Int.ofNat 29554212,
    Int.ofNat 2765820, Int.negSucc 19145287, Int.ofNat 5706506, Int.ofNat 2066376, Int.negSucc 752598, Int.ofNat 3657935, Int.ofNat 2812141, Int.ofNat 7984243,
    Int.negSucc 9336408, Int.ofNat 3689421, Int.negSucc 3112793, Int.negSucc 11457419, Int.ofNat 14063775, Int.negSucc 5541772, Int.negSucc 2096480, Int.ofNat 9741033,
    Int.negSucc 15256680, Int.negSucc 5608381, Int.ofNat 18501623, Int.ofNat 3170712, Int.negSucc 12086261, Int.ofNat 1400863, Int.ofNat 10061413, Int.ofNat 1442581,
    Int.negSucc 3612008, Int.negSucc 1773887, Int.negSucc 1997634, Int.negSucc 2271022, Int.negSucc 439307, Int.ofNat 810932, Int.ofNat 1119808, Int.ofNat 1079803,
    Int.ofNat 616519, Int.ofNat 157920, Int.negSucc 46172, Int.negSucc 125434, Int.negSucc 137883, Int.negSucc 106505, Int.negSucc 57147, Int.negSucc 27647,
    Int.negSucc 14217, Int.negSucc 2716, Int.negSucc 1561, Int.negSucc 550, Int.ofNat 269, Int.negSucc 243, Int.ofNat 118, Int.negSucc 50
],
  [
    Int.ofNat 1527139385557, Int.negSucc 2922053074631, Int.ofNat 2535128177007, Int.negSucc 1928201141326, Int.ofNat 1171453869175, Int.negSucc 372853275015, Int.negSucc 338077922047, Int.ofNat 844023780483,
    Int.negSucc 1077363842777, Int.ofNat 1042898034955, Int.negSucc 813271948271, Int.ofNat 498752838223, Int.negSucc 205624577928, Int.ofNat 2464576229, Int.ofNat 92675821763, Int.negSucc 102638794331,
    Int.ofNat 68633928255, Int.negSucc 27847136431, Int.ofNat 971870016, Int.ofNat 8390012929, Int.negSucc 6624400556, Int.ofNat 1820879977, Int.ofNat 1197457368, Int.negSucc 1593190675,
    Int.ofNat 671532330, Int.ofNat 163229415, Int.negSucc 382829921, Int.ofNat 191185511, Int.ofNat 30955368, Int.negSucc 99048714, Int.ofNat 47281844, Int.ofNat 9494130,
    Int.negSucc 28850488, Int.ofNat 8864015, Int.ofNat 5140159, Int.negSucc 6374485, Int.ofNat 4591749, Int.ofNat 5336568, Int.ofNat 1030192, Int.ofNat 2257926,
    Int.negSucc 5086611, Int.ofNat 1808221, Int.negSucc 6395619, Int.negSucc 4012717, Int.ofNat 10985568, Int.negSucc 8239251, Int.ofNat 985746, Int.ofNat 5529120,
    Int.negSucc 15745866, Int.ofNat 3257821, Int.ofNat 18858012, Int.negSucc 4023636, Int.negSucc 11081122, Int.ofNat 6246489, Int.ofNat 9066875, Int.negSucc 1404914,
    Int.negSucc 3803481, Int.negSucc 1426434, Int.negSucc 2185282, Int.negSucc 1905493, Int.ofNat 241798, Int.ofNat 1004155, Int.ofNat 1054267, Int.ofNat 1060369,
    Int.ofNat 454330, Int.negSucc 10780, Int.negSucc 40794, Int.negSucc 131723, Int.negSucc 161310, Int.negSucc 72119, Int.negSucc 47677, Int.negSucc 28608,
    Int.negSucc 3507, Int.negSucc 4558, Int.negSucc 858, Int.ofNat 440, Int.negSucc 522, Int.ofNat 256, Int.negSucc 109, Int.ofNat 37
]
]

private def st_HH_ccc5_p3 : List (List Int) := [
  [
    Int.ofNat 125782654763, Int.negSucc 393065515081, Int.ofNat 769523171603, Int.negSucc 1252949044886, Int.ofNat 1678693316376, Int.negSucc 1901146627519, Int.ofNat 1842451946567, Int.negSucc 1516156402619,
    Int.ofNat 1017159958747, Int.negSucc 482509295541, Int.ofNat 40188213511, Int.ofNat 232743421565, Int.negSucc 326488037169, Int.ofNat 286482605720, Int.negSucc 182904102874, Int.ofNat 78590859619,
    Int.negSucc 9226605456, Int.negSucc 19037315383, Int.ofNat 19081126157, Int.negSucc 8527436708, Int.negSucc 335945524, Int.ofNat 3440733908, Int.negSucc 2401767565, Int.ofNat 365692297,
    Int.ofNat 727052685, Int.negSucc 678164073, Int.ofNat 176726865, Int.ofNat 159745102, Int.negSucc 181348233, Int.ofNat 48304412, Int.ofNat 43616171, Int.negSucc 50972383,
    Int.ofNat 7409226, Int.ofNat 17335427, Int.negSucc 14888454, Int.ofNat 4415273, Int.ofNat 9253400, Int.negSucc 2382339, Int.ofNat 3312965, Int.negSucc 1108581,
    Int.negSucc 3770496, Int.negSucc 202249, Int.negSucc 6543715, Int.ofNat 2767953, Int.ofNat 5216115, Int.negSucc 8534882, Int.ofNat 3653059, Int.negSucc 543299,
    Int.negSucc 12604089, Int.ofNat 12054079, Int.ofNat 14892049, Int.negSucc 10336083, Int.negSucc 7293226, Int.ofNat 10087284, Int.ofNat 6610026, Int.negSucc 3859013,
    Int.negSucc 3518833, Int.negSucc 1197045, Int.negSucc 2208969, Int.negSucc 1266227, Int.ofNat 676319, Int.ofNat 1077229, Int.ofNat 1141901, Int.ofNat 887242,
    Int.ofNat 216194, Int.negSucc 28629, Int.negSucc 68146, Int.negSucc 172338, Int.negSucc 124963, Int.negSucc 59485, Int.negSucc 46561, Int.negSucc 14687,
    Int.negSucc 3851, Int.negSucc 3739, Int.ofNat 577, Int.negSucc 333, Int.negSucc 84, Int.ofNat 113, Int.negSucc 75, Int.ofNat 36
],
  [
    Int.negSucc 1272495306758, Int.ofNat 2477413490417, Int.negSucc 2272787180945, Int.ofNat 1931084947669, Int.negSucc 1467227116008, Int.ofNat 922786312355, Int.negSucc 366870103648, Int.negSucc 117579572991,
    Int.ofNat 458151452036, Int.negSucc 617146413497, Int.ofNat 604112515090, Int.negSucc 470182455623, Int.ofNat 286981974890, Int.negSucc 119999482748, Int.ofNat 8606665304, Int.ofNat 39842452373,
    Int.negSucc 41956788304, Int.ofNat 23195523580, Int.negSucc 4267664773, Int.negSucc 5272636600, Int.ofNat 5805633997, Int.negSucc 2313242388, Int.negSucc 715983032, Int.ofNat 1578159887,
    Int.negSucc 894161549, Int.negSucc 25523018, Int.ofNat 411537605, Int.negSucc 283218405, Int.ofNat 12620353, Int.ofNat 111792435, Int.negSucc 81688864, Int.negSucc 2183449,
    Int.ofNat 33849907, Int.negSucc 16622247, Int.negSucc 6756617, Int.ofNat 19290786, Int.negSucc 1892729, Int.negSucc 4686906, Int.ofNat 9664062, Int.negSucc 9012314,
    Int.negSucc 1942897, Int.ofNat 426928, Int.negSucc 6651763, Int.ofNat 7692097, Int.negSucc 580500, Int.negSucc 7238450, Int.ofNat 4644045, Int.negSucc 5927510,
    Int.negSucc 6324525, Int.ofNat 18023298, Int.ofNat 7635830, Int.negSucc 14169816, Int.negSucc 1424841, Int.ofNat 12206567, Int.ofNat 2902839, Int.negSucc 5665265,
    Int.negSucc 2753837, Int.negSucc 921824, Int.negSucc 2153510, Int.negSucc 651453, Int.ofNat 1076544, Int.ofNat 1133484, Int.ofNat 1122944, Int.ofNat 644045,
    Int.ofNat 41691, Int.negSucc 12081, Int.negSucc 129566, Int.negSucc 183547, Int.negSucc 73930, Int.negSucc 69147, Int.negSucc 33817, Int.negSucc 2396,
    Int.negSucc 9701, Int.ofNat 1159, Int.negSucc 189, Int.negSucc 737, Int.ofNat 592, Int.negSucc 339, Int.ofNat 151, Int.negSucc 56
],
  [
    Int.ofNat 188234178684, Int.negSucc 290743561222, Int.ofNat 47708360263, Int.ofNat 308991526199, Int.negSucc 706310740850, Int.ofNat 1051582165346, Int.negSucc 1255618087392, Int.ofNat 1263058572824,
    Int.negSucc 1075279019890, Int.ofNat 752265509784, Int.negSucc 389807271324, Int.ofNat 82265024294, Int.ofNat 111178642227, Int.negSucc 181235800535, Int.ofNat 160059149990, Int.negSucc 97581296492,
    Int.ofNat 36903560695, Int.negSucc 260007137, Int.negSucc 11080388986, Int.ofNat 7599185670, Int.negSucc 867739500, Int.negSucc 2717916270, Int.ofNat 2493930907, Int.negSucc 683969918,
    Int.negSucc 616766812, Int.ofNat 777707226, Int.negSucc 299378843, Int.negSucc 134243626, Int.ofNat 222331896, Int.negSucc 95886489, Int.negSucc 40738692, Int.ofNat 65706994,
    Int.negSucc 25474529, Int.negSucc 9567343, Int.ofNat 18452361, Int.ofNat 3963345, Int.negSucc 5623119, Int.ofNat 3450134, Int.ofNat 5800853, Int.negSucc 15649799,
    Int.ofNat 4948297, Int.negSucc 1264874, Int.negSucc 7229534, Int.ofNat 12769615, Int.negSucc 6633361, Int.negSucc 5496805, Int.ofNat 5298247, Int.negSucc 9649443,
    Int.ofNat 1148528, Int.ofNat 19953121, Int.negSucc 1237475, Int.negSucc 14462575, Int.ofNat 5341449, Int.ofNat 12017687, Int.negSucc 1685370, Int.negSucc 6397842,
    Int.negSucc 1358465, Int.negSucc 960468, Int.negSucc 2057522, Int.ofNat 76442, Int.ofNat 1383425, Int.ofNat 1169449, Int.ofNat 902020, Int.ofNat 423567,
    Int.ofNat 24228, Int.negSucc 123592, Int.negSucc 147061, Int.negSucc 121828, Int.negSucc 100590, Int.negSucc 43888, Int.negSucc 16056, Int.negSucc 12420,
    Int.ofNat 171, Int.negSucc 845, Int.negSucc 602, Int.ofNat 458, Int.negSucc 254, Int.ofNat 93, Int.negSucc 22, Int.ofNat 1
],
  [
    Int.ofNat 769078858304, Int.negSucc 1553826979831, Int.ofNat 1581226962384, Int.negSucc 1570614176248, Int.ofNat 1465849643636, Int.negSucc 1232785092485, Int.ofNat 879961404445, Int.negSucc 461467717529,
    Int.ofNat 59639138712, Int.ofNat 245469775153, Int.negSucc 405857378335, Int.ofNat 420966045457, Int.negSucc 332225776621, Int.ofNat 201107183510, Int.negSucc 82704185858, Int.ofNat 7624454332,
    Int.ofNat 21298833391, Int.negSucc 19625141324, Int.ofNat 7230120125, Int.ofNat 2272570753, Int.negSucc 4726109470, Int.ofNat 2527644781, Int.ofNat 307235314, Int.negSucc 1485814761,
    Int.ofNat 1038394515, Int.negSucc 107027180, Int.negSucc 408678476, Int.ofNat 350989685, Int.negSucc 72565815, Int.negSucc 113573922, Int.ofNat 104033824, Int.negSucc 18222379,
    Int.negSucc 37620636, Int.ofNat 38694460, Int.negSucc 2895890, Int.negSucc 5805231, Int.ofNat 9558446, Int.negSucc 2076206, Int.negSucc 766628, Int.negSucc 11583220,
    Int.ofNat 7419220, Int.negSucc 5273696, Int.negSucc 3324938, Int.ofNat 14374629, Int.negSucc 12875273, Int.negSucc 1285887, Int.ofNat 4792088, Int.negSucc 11623584,
    Int.ofNat 8820256, Int.ofNat 17303819, Int.negSucc 10097302, Int.negSucc 10647557, Int.ofNat 11758214, Int.ofNat 8657641, Int.negSucc 6025649, Int.negSucc 5405102,
    Int.negSucc 178651, Int.negSucc 1301206, Int.negSucc 1684076, Int.ofNat 855273, Int.ofNat 1574831, Int.ofNat 937226, Int.ofNat 746673, Int.ofNat 322350,
    Int.negSucc 154190, Int.negSucc 133014, Int.negSucc 102331, Int.negSucc 152773, Int.negSucc 70354, Int.negSucc 21763, Int.negSucc 22510, Int.negSucc 3509,
    Int.ofNat 833, Int.negSucc 2042, Int.ofNat 541, Int.ofNat 135, Int.negSucc 310, Int.ofNat 230, Int.negSucc 120, Int.ofNat 50
],
  [
    Int.negSucc 636626560660, Int.ofNat 1165996990728, Int.negSucc 863758315383, Int.ofNat 423007566262, Int.ofNat 70731079521, Int.negSucc 518773485707, Int.ofNat 832653430483, Int.negSucc 958775499442,
    Int.ofNat 894574044992, Int.negSucc 687781555776, Int.ofNat 417645871450, Int.negSucc 165599978702, Int.negSucc 11778889512, Int.ofNat 96326167739, Int.negSucc 104494977838, Int.ofNat 71021120183,
    Int.negSucc 29927975940, Int.ofNat 1875955972, Int.ofNat 8379064769, Int.negSucc 6618976357, Int.ofNat 1292565824, Int.ofNat 2071416224, Int.negSucc 2272694128, Int.ofNat 819722100,
    Int.ofNat 457871175, Int.negSucc 776109068, Int.ofNat 393733886, Int.ofNat 59673482, Int.negSucc 238462874, Int.ofNat 144450628, Int.ofNat 1373266, Int.negSucc 67234860,
    Int.ofNat 44672036, Int.ofNat 10470506, Int.negSucc 23204361, Int.ofNat 19009307, Int.ofNat 3484378, Int.negSucc 12868686, Int.ofNat 6062209, Int.negSucc 9545214,
    Int.ofNat 3545718, Int.negSucc 3328664, Int.ofNat 802120, Int.ofNat 9824340, Int.negSucc 14602012, Int.ofNat 3898830, Int.ofNat 1954057, Int.negSucc 10230618,
    Int.ofNat 15055162, Int.ofNat 9503689, Int.negSucc 16351551, Int.negSucc 2573837, Int.ofNat 15244173, Int.ofNat 2657143, Int.negSucc 8517061, Int.negSucc 3362791,
    Int.ofNat 452937, Int.negSucc 1716837, Int.negSucc 947012, Int.ofNat 1593372, Int.ofNat 1324311, Int.ofNat 790079, Int.ofNat 728970, Int.negSucc 9096,
    Int.negSucc 211491, Int.negSucc 33734, Int.negSucc 176560, Int.negSucc 133086, Int.negSucc 16939, Int.negSucc 38900, Int.negSucc 12653, Int.ofNat 5473,
    Int.negSucc 5681, Int.ofNat 1237, Int.ofNat 468, Int.negSucc 798, Int.ofNat 544, Int.negSucc 264, Int.ofNat 101, Int.negSucc 32
],
  [
    Int.negSucc 242514502755, Int.ofNat 560827917190, Int.negSucc 756161285072, Int.ofNat 987479503160, Int.negSucc 1152622062381, Int.ofNat 1170884198339, Int.negSucc 1014056874906, Int.ofNat 715900234798,
    Int.negSucc 356587195259, Int.ofNat 29669829836, Int.ofNat 193391285033, Int.negSucc 285781296637, Int.ofNat 266776676250, Int.negSucc 184542642013, Int.ofNat 91074234711, Int.negSucc 21948050435,
    Int.negSucc 11306565631, Int.ofNat 16257932358, Int.negSucc 8183680593, Int.negSucc 217232368, Int.ofNat 3495306584, Int.negSucc 2382194802, Int.ofNat 27364336, Int.ofNat 1252971120,
    Int.negSucc 1062175852, Int.ofNat 228094740, Int.ofNat 350590330, Int.negSucc 400438173, Int.ofNat 134581201, Int.ofNat 89168609, Int.negSucc 135103946, Int.ofNat 58284228,
    Int.ofNat 24827303, Int.negSucc 35538246, Int.ofNat 16487623, Int.ofNat 13083529, Int.negSucc 14057067, Int.negSucc 1225249, Int.ofNat 6009741, Int.negSucc 12594274,
    Int.ofNat 5882941, Int.negSucc 1080323, Int.ofNat 418623, Int.ofNat 5014351, Int.negSucc 11782630, Int.ofNat 6632216, Int.negSucc 996175, Int.negSucc 4897928,
    Int.ofNat 16311781, Int.negSucc 1534713, Int.negSucc 16544446, Int.ofNat 6895043, Int.ofNat 14227674, Int.negSucc 3960606, Int.negSucc 8893956, Int.negSucc 854501,
    Int.ofNat 503274, Int.negSucc 1919743, Int.negSucc 11736, Int.ofNat 1854918, Int.ofNat 1163427, Int.ofNat 728801, Int.ofNat 383701, Int.negSucc 143239,
    Int.negSucc 134980, Int.negSucc 101317, Int.negSucc 173958, Int.negSucc 74876, Int.negSucc 23161, Int.negSucc 32608, Int.ofNat 1113, Int.negSucc 29,
    Int.negSucc 3943, Int.ofNat 2685, Int.negSucc 1163, Int.ofNat 197, Int.ofNat 137, Int.negSucc 155, Int.ofNat 93, Int.negSucc 41
],
  [
    Int.ofNat 599722557255, Int.negSucc 1148003276391, Int.ofNat 996431023439, Int.negSucc 755524721342, Int.ofNat 449476886000, Int.negSucc 118710675922, Int.negSucc 184598696168, Int.ofNat 409104613192,
    Int.negSucc 520518763775, Int.ofNat 513852029844, Int.negSucc 415095176840, Int.ofNat 270790322425, Int.negSucc 130137894849, Int.ofNat 28000052532, Int.ofNat 23750347630, Int.negSucc 33922874033,
    Int.ofNat 21904393400, Int.negSucc 6138800200, Int.negSucc 3057895862, Int.ofNat 4326266833, Int.negSucc 1468010677, Int.negSucc 1255708493, Int.ofNat 1902527146, Int.negSucc 935309619,
    Int.negSucc 253478605, Int.ofNat 723757364, Int.negSucc 477953400, Int.ofNat 8512141, Int.ofNat 236195786, Int.negSucc 190775932, Int.ofNat 26279309, Int.ofNat 80343340,
    Int.negSucc 67569840, Int.ofNat 15944970, Int.ofNat 25571348, Int.negSucc 21411776, Int.ofNat 943923, Int.ofNat 5439944, Int.negSucc 6166481, Int.negSucc 4257793,
    Int.ofNat 7166509, Int.negSucc 3736327, Int.ofNat 1558507, Int.ofNat 620018, Int.negSucc 7508945, Int.ofNat 7844893, Int.negSucc 2367114, Int.ofNat 1087917,
    Int.ofNat 11970124, Int.negSucc 11253900, Int.negSucc 10828423, Int.ofNat 14722218, Int.ofNat 8804180, Int.negSucc 9695933, Int.negSucc 6814613, Int.ofNat 1462390,
    Int.negSucc 32250, Int.negSucc 1932011, Int.ofNat 921889, Int.ofNat 2060192, Int.ofNat 857410, Int.ofNat 506029, Int.ofNat 160487, Int.negSucc 197053,
    Int.negSucc 97964, Int.negSucc 164784, Int.negSucc 132290, Int.negSucc 26045, Int.negSucc 52902, Int.negSucc 3493, Int.ofNat 4043, Int.negSucc 10380,
    Int.ofNat 6261, Int.negSucc 2224, Int.negSucc 116, Int.ofNat 763, Int.negSucc 625, Int.ofNat 343, Int.negSucc 148, Int.ofNat 53
],
  [
    Int.ofNat 25387008362, Int.negSucc 103919132710, Int.ofNat 252862369578, Int.negSucc 465606071272, Int.ofNat 689974546375, Int.negSucc 862418722840, Int.ofNat 926243610622, Int.negSucc 853406410114,
    Int.ofNat 658512527749, Int.negSucc 395526349096, Int.ofNat 136781713235, Int.ofNat 55825726930, Int.negSucc 152947475744, Int.ofNat 162959858140, Int.negSucc 119891911276, Int.ofNat 63014029404,
    Int.negSucc 19674661364, Int.negSucc 1131313158, Int.ofNat 4610061023, Int.negSucc 1006168807, Int.negSucc 2003000526, Int.ofNat 2017069638, Int.negSucc 354164524, Int.negSucc 953089791,
    Int.ofNat 1036540176, Int.negSucc 351825541, Int.negSucc 280574489, Int.ofNat 418519805, Int.negSucc 190998268, Int.negSucc 64384837, Int.ofNat 148988706, Int.negSucc 72902162,
    Int.negSucc 16822674, Int.ofNat 52839894, Int.negSucc 26657218, Int.negSucc 8436948, Int.ofNat 16128407, Int.negSucc 10124811, Int.negSucc 3753898, Int.ofNat 6682101,
    Int.negSucc 1087836, Int.negSucc 2879465, Int.ofNat 4008518, Int.negSucc 5554739, Int.negSucc 1044173, Int.ofNat 8327578, Int.negSucc 3619516, Int.ofNat 5796622,
    Int.ofNat 4197536, Int.negSucc 16708632, Int.negSucc 779339, Int.ofNat 18087815, Int.ofNat 79253, Int.negSucc 12693833, Int.negSucc 2609651, Int.ofNat 2852819,
    Int.negSucc 1409753, Int.negSucc 1377830, Int.ofNat 2053985, Int.ofNat 1810953, Int.ofNat 421131, Int.ofNat 316773, Int.ofNat 75661, Int.negSucc 219727,
    Int.negSucc 188720, Int.negSucc 88856, Int.negSucc 89491, Int.negSucc 74829, Int.ofNat 6121, Int.negSucc 7626, Int.negSucc 10636, Int.ofNat 8301,
    Int.negSucc 3709, Int.ofNat 332, Int.ofNat 738, Int.negSucc 635, Int.ofNat 309, Int.negSucc 101, Int.ofNat 19, Int.ofNat 1
]
]

private def st_HH_ccc5_p4 : List (List Int) := [
  [
    Int.negSucc 242720787314, Int.ofNat 527690756251, Int.negSucc 628495813577, Int.ofNat 722727943571, Int.negSucc 737961840418, Int.ofNat 630067022925, Int.negSucc 405262693928, Int.ofNat 118300436213,
    Int.ofNat 151675305614, Int.negSucc 335050033411, Int.ofNat 398835518525, Int.negSucc 354827546461, Int.ofNat 247347066894, Int.negSucc 129248261017, Int.ofNat 39522067674, Int.ofNat 7490796633,
    Int.negSucc 19020202750, Int.ofNat 12334945726, Int.negSucc 2916267280, Int.negSucc 1694975456, Int.ofNat 1417155006, Int.ofNat 505980522, Int.negSucc 1462742724, Int.ofNat 949654614,
    Int.ofNat 75411803, Int.negSucc 645212371, Int.ofNat 515312088, Int.negSucc 76541401, Int.negSucc 215391284, Int.ofNat 218358026, Int.negSucc 53731646, Int.negSucc 65466725,
    Int.ofNat 79443133, Int.negSucc 22560353, Int.negSucc 24709218, Int.ofNat 24663943, Int.negSucc 7477913, Int.negSucc 10074798, Int.ofNat 8892267, Int.ofNat 2465433,
    Int.negSucc 6152584, Int.ofNat 3050828, Int.ofNat 1069428, Int.negSucc 8992739, Int.ofNat 7601059, Int.ofNat 5221488, Int.negSucc 4102794, Int.ofNat 8763673,
    Int.negSucc 5154182, Int.negSucc 15819790, Int.ofNat 10640442, Int.ofNat 15024678, Int.negSucc 9588874, Int.negSucc 11114079, Int.ofNat 2258703, Int.ofNat 1994997,
    Int.negSucc 2462546, Int.ofNat 61129, Int.ofNat 2639260, Int.ofNat 1167446, Int.ofNat 45080, Int.ofNat 351564, Int.negSucc 48021, Int.negSucc 389223,
    Int.negSucc 41161, Int.negSucc 61728, Int.negSucc 164786, Int.ofNat 14249, Int.ofNat 3119, Int.negSucc 29828, Int.ofNat 14162, Int.negSucc 1464,
    Int.negSucc 3508, Int.ofNat 2836, Int.negSucc 984, Int.negSucc 89, Int.ofNat 352, Int.negSucc 266, Int.ofNat 136, Int.negSucc 55
],
  [
    Int.ofNat 199161134370, Int.negSucc 345272191654, Int.ofNat 194500315151, Int.ofNat 28162678305, Int.negSucc 279555564078, Int.ofNat 504804379277, Int.negSucc 650613634507, Int.ofNat 682793954076,
    Int.negSucc 599723544293, Int.ofNat 433862655414, Int.negSucc 239066218609, Int.ofNat 69382006888, Int.ofNat 40446892829, Int.negSucc 83717455403, Int.ofNat 77226948063, Int.negSucc 47913450485,
    Int.ofNat 18948071679, Int.negSucc 1928034501, Int.negSucc 2916570720, Int.ofNat 1306096133, Int.ofNat 1012841259, Int.negSucc 1461706697, Int.ofNat 412585607, Int.ofNat 656565120,
    Int.negSucc 878596606, Int.ofNat 384117434, Int.ofNat 187746680, Int.negSucc 388241869, Int.ofNat 233117465, Int.ofNat 24199559, Int.negSucc 139267084, Int.ofNat 101683970,
    Int.negSucc 3326294, Int.negSucc 51571141, Int.ofNat 36071736, Int.negSucc 3714652, Int.negSucc 19201826, Int.ofNat 13813969, Int.ofNat 1387760, Int.negSucc 4194002,
    Int.ofNat 582167, Int.ofNat 2470724, Int.negSucc 4609778, Int.negSucc 3754188, Int.ofNat 12006262, Int.negSucc 982857, Int.negSucc 1517381, Int.ofNat 7740854,
    Int.negSucc 13388155, Int.negSucc 7479276, Int.ofNat 19108390, Int.ofNat 4938497, Int.negSucc 15927661, Int.negSucc 5088285, Int.ofNat 4918979, Int.negSucc 105897,
    Int.negSucc 2309390, Int.ofNat 1570416, Int.ofNat 2537837, Int.ofNat 303139, Int.ofNat 135189, Int.ofNat 312630, Int.negSucc 477126, Int.negSucc 134295,
    Int.ofNat 48187, Int.negSucc 261031, Int.negSucc 12539, Int.ofNat 37460, Int.negSucc 61619, Int.ofNat 19989, Int.ofNat 4717, Int.negSucc 10976,
    Int.ofNat 6804, Int.negSucc 1864, Int.negSucc 518, Int.ofNat 929, Int.negSucc 624, Int.ofNat 295, Int.negSucc 110, Int.ofNat 33
],
  [
    Int.ofNat 279835201316, Int.negSucc 571957467417, Int.ofNat 601215566710, Int.negSucc 627000341684, Int.ofNat 622975176937, Int.negSucc 567081795988, Int.ofNat 451878607954, Int.negSucc 290345146143,
    Int.ofNat 113465200119, Int.ofNat 40654107998, Int.negSucc 141492684385, Int.ofNat 177587630582, Int.negSucc 159011654486, Int.ofNat 110218324807, Int.negSucc 57722288662, Int.ofNat 19443801235,
    Int.negSucc 565895885, Int.negSucc 3665500876, Int.ofNat 1528583485, Int.ofNat 689224057, Int.negSucc 850376267, Int.negSucc 206947723, Int.ofNat 940780579, Int.negSucc 742800700,
    Int.ofNat 27259288, Int.ofNat 487415917, Int.negSucc 473980182, Int.ofNat 135996581, Int.ofNat 171290218, Int.negSucc 223796833, Int.ofNat 97868747, Int.ofNat 44774120,
    Int.negSucc 89305144, Int.ofNat 40932460, Int.ofNat 12499801, Int.negSucc 34266473, Int.ofNat 15670189, Int.ofNat 8373527, Int.negSucc 12285332, Int.ofNat 5648402,
    Int.ofNat 587872, Int.negSucc 3963843, Int.negSucc 1441403, Int.ofNat 3069549, Int.ofNat 8442103, Int.negSucc 4249618, Int.ofNat 1816612, Int.ofNat 1000088,
    Int.negSucc 14840851, Int.ofNat 6136430, Int.ofNat 18377151, Int.negSucc 7956502, Int.negSucc 15444756, Int.ofNat 1894053, Int.ofNat 5034864, Int.negSucc 2285517,
    Int.negSucc 1336750, Int.ofNat 2805384, Int.ofNat 1787379, Int.negSucc 59020, Int.ofNat 104865, Int.negSucc 118239, Int.negSucc 230064, Int.negSucc 52200,
    Int.negSucc 183619, Int.negSucc 74847, Int.ofNat 12291, Int.negSucc 37234, Int.ofNat 634, Int.ofNat 8784, Int.negSucc 7261, Int.ofNat 1494,
    Int.ofNat 1732, Int.negSucc 1913, Int.ofNat 958, Int.negSucc 194, Int.negSucc 105, Int.ofNat 132, Int.negSucc 80, Int.ofNat 36
],
  [
    Int.negSucc 442121878238, Int.ofNat 812937488621, Int.negSucc 617245012231, Int.ofNat 345656528377, Int.negSucc 60960902704, Int.negSucc 178800415470, Int.ofNat 335393019638, Int.negSucc 396944179386,
    Int.ofNat 375650754475, Int.negSucc 299332771693, Int.ofNat 200811756407, Int.negSucc 108491175805, Int.ofNat 40296599423, Int.negSucc 1848671263, Int.negSucc 11450936875, Int.ofNat 9663496427,
    Int.negSucc 3054858161, Int.negSucc 1732316230, Int.ofNat 2710220733, Int.negSucc 1246456988, Int.negSucc 403569162, Int.ofNat 899357651, Int.negSucc 345670713, Int.negSucc 401493769,
    Int.ofNat 656610640, Int.negSucc 351311383, Int.negSucc 103845501, Int.ofNat 337484013, Int.negSucc 242921385, Int.ofNat 16716932, Int.ofNat 132392302, Int.negSucc 125700685,
    Int.ofNat 26864076, Int.ofNat 43569870, Int.negSucc 51673212, Int.ofNat 14086874, Int.ofNat 17660857, Int.negSucc 18346023, Int.ofNat 4139906, Int.ofNat 5626583,
    Int.negSucc 8767019, Int.ofNat 1785823, Int.ofNat 2113574, Int.ofNat 4315411, Int.ofNat 4272491, Int.negSucc 4811789, Int.ofNat 1465830, Int.negSucc 5386471,
    Int.negSucc 7356701, Int.ofNat 15809574, Int.ofNat 8788705, Int.negSucc 17297899, Int.negSucc 9084114, Int.ofNat 7769299, Int.ofNat 2226654, Int.negSucc 3913065,
    Int.ofNat 740014, Int.ofNat 3367449, Int.ofNat 896449, Int.negSucc 598932, Int.ofNat 17738, Int.ofNat 99619, Int.negSucc 330681, Int.negSucc 160424,
    Int.negSucc 16834, Int.negSucc 80686, Int.negSucc 17219, Int.ofNat 1425, Int.ofNat 35, Int.negSucc 518, Int.negSucc 3673, Int.ofNat 5187,
    Int.negSucc 3312, Int.ofNat 808, Int.ofNat 569, Int.negSucc 816, Int.ofNat 572, Int.negSucc 291, Int.ofNat 118, Int.negSucc 40
],
  [
    Int.ofNat 100343619441, Int.negSucc 132666591956, Int.negSucc 50361017334, Int.ofNat 291744930214, Int.negSucc 516913574838, Int.ofNat 657311333074, Int.negSucc 672878126892, Int.ofNat 564722655846,
    Int.negSucc 372624727141, Int.ofNat 158024635039, Int.ofNat 20105471743, Int.negSucc 125901521447, Int.ofNat 155017222071, Int.negSucc 128849207116, Int.ofNat 79446886844, Int.negSucc 34039603352,
    Int.ofNat 6189137861, Int.ofNat 4009517166, Int.negSucc 3860555512, Int.ofNat 1017187328, Int.ofNat 442972828, Int.negSucc 177891764, Int.negSucc 493781962, Int.ofNat 589736322,
    Int.negSucc 113387356, Int.negSucc 351778910, Int.ofNat 426978944, Int.negSucc 154188530, Int.negSucc 136587120, Int.ofNat 222687906, Int.negSucc 115512525, Int.negSucc 36594500,
    Int.ofNat 94561738, Int.negSucc 60368244, Int.negSucc 4873974, Int.ofNat 37385703, Int.negSucc 24357998, Int.negSucc 1412809, Int.ofNat 13015831, Int.negSucc 12476859,
    Int.negSucc 58799, Int.ofNat 7200262, Int.negSucc 2364860, Int.ofNat 8278535, Int.negSucc 242461, Int.negSucc 7010215, Int.ofNat 1771473, Int.negSucc 7201341,
    Int.ofNat 1999289, Int.ofNat 18042761, Int.negSucc 4959702, Int.negSucc 19784791, Int.ofNat 1553941, Int.ofNat 9120515, Int.negSucc 2570175, Int.negSucc 3189936,
    Int.ofNat 3271945, Int.ofNat 2888845, Int.negSucc 685080, Int.negSucc 529270, Int.ofNat 524201, Int.negSucc 340179, Int.negSucc 354523, Int.ofNat 97045,
    Int.negSucc 126822, Int.negSucc 62434, Int.ofNat 28718, Int.negSucc 9989, Int.negSucc 612, Int.negSucc 3608, Int.ofNat 5694, Int.negSucc 2925,
    Int.negSucc 343, Int.ofNat 1621, Int.negSucc 1345, Int.ofNat 678, Int.negSucc 222, Int.ofNat 31, Int.ofNat 14, Int.negSucc 14
],
  [
    Int.negSucc 87706029382, Int.ofNat 101807118767, Int.ofNat 82401221523, Int.negSucc 285803793898, Int.ofNat 407515909095, Int.negSucc 385725350420, Int.ofNat 224709404546, Int.ofNat 11662815897,
    Int.negSucc 234026854090, Int.ofNat 369440492394, Int.negSucc 389914478043, Int.ofNat 315675301218, Int.negSucc 196270227164, Int.ofNat 82851077145, Int.negSucc 7075031208, Int.negSucc 25246364511,
    Int.ofNat 26773298451, Int.negSucc 15672152177, Int.ofNat 5207122850, Int.negSucc 253573342, Int.negSucc 412410486, Int.negSucc 209005282, Int.ofNat 337805676, Int.ofNat 109696498,
    Int.negSucc 452388400, Int.ofNat 347025160, Int.ofNat 31132902, Int.negSucc 284445974, Int.ofNat 245361269, Int.negSucc 38919712, Int.negSucc 125540514, Int.ofNat 130224168,
    Int.negSucc 39094539, Int.negSucc 44474335, Int.ofNat 60213754, Int.negSucc 22074499, Int.negSucc 14800726, Int.ofNat 21798724, Int.negSucc 11337054, Int.negSucc 7369794,
    Int.ofNat 11568542, Int.negSucc 836590, Int.ofNat 514875, Int.ofNat 10244942, Int.negSucc 9089861, Int.negSucc 4480892, Int.ofNat 3118598, Int.negSucc 7186615,
    Int.ofNat 11405692, Int.ofNat 11199809, Int.negSucc 18186311, Int.negSucc 12333683, Int.ofNat 10776579, Int.ofNat 4848477, Int.negSucc 6065185, Int.ofNat 31436,
    Int.ofNat 4755297, Int.ofNat 689870, Int.negSucc 1191168, Int.ofNat 176089, Int.ofNat 110527, Int.negSucc 359866, Int.negSucc 169488, Int.ofNat 1798,
    Int.negSucc 38734, Int.negSucc 90304, Int.ofNat 50490, Int.ofNat 12713, Int.negSucc 44380, Int.ofNat 31455, Int.negSucc 6034, Int.negSucc 8003,
    Int.ofNat 9023, Int.negSucc 4874, Int.ofNat 1316, Int.ofNat 242, Int.negSucc 511, Int.ofNat 346, Int.negSucc 165, Int.ofNat 63
],
  [
    Int.negSucc 54286395953, Int.ofNat 83101964583, Int.negSucc 6442592636, Int.negSucc 117752053400, Int.ofNat 272809088028, Int.negSucc 424862364463, Int.ofNat 530233187096, Int.negSucc 552955888341,
    Int.ofNat 482473869770, Int.negSucc 340568462702, Int.ofNat 172347691993, Int.negSucc 26340470217, Int.negSucc 65446918642, Int.ofNat 97011413494, Int.negSucc 84397514022, Int.ofNat 52737888573,
    Int.negSucc 23040438051, Int.ofNat 5211108270, Int.ofNat 1121685003, Int.negSucc 1248344614, Int.ofNat 96434500, Int.ofNat 224112743, Int.ofNat 134149303, Int.negSucc 347460873,
    Int.ofNat 138480037, Int.ofNat 215528408, Int.negSucc 335336493, Int.ofNat 160240326, Int.ofNat 89348962, Int.negSucc 200569419, Int.ofNat 122732589, Int.ofNat 15421111,
    Int.negSucc 89809266, Int.ofNat 68810546, Int.negSucc 2438290, Int.negSucc 38031961, Int.ofNat 30669444, Int.negSucc 6148226, Int.negSucc 16798058, Int.ofNat 15483165,
    Int.ofNat 1246090, Int.negSucc 3032948, Int.ofNat 9551712, Int.negSucc 1132234, Int.negSucc 11400488, Int.ofNat 2815125, Int.ofNat 528866, Int.negSucc 1502850,
    Int.ofNat 15126609, Int.negSucc 3836231, Int.negSucc 22322732, Int.ofNat 1544701, Int.ofNat 13674996, Int.negSucc 3127954, Int.negSucc 5531695, Int.ofNat 4336849,
    Int.ofNat 3384353, Int.negSucc 1003009, Int.negSucc 919450, Int.ofNat 396040, Int.ofNat 110428, Int.negSucc 659693, Int.ofNat 79551, Int.ofNat 145372,
    Int.negSucc 340523, Int.ofNat 144084, Int.ofNat 59535, Int.negSucc 131604, Int.ofNat 83395, Int.negSucc 13097, Int.negSucc 21823, Int.ofNat 22792,
    Int.negSucc 11719, Int.ofNat 2906, Int.ofNat 718, Int.negSucc 1225, Int.ofNat 776, Int.negSucc 346, Int.ofNat 122, Int.negSucc 35
],
  [
    Int.negSucc 88301576798, Int.ofNat 199620405007, Int.negSucc 259288197819, Int.ofNat 330322712506, Int.negSucc 379945159125, Int.ofNat 379653405105, Int.negSucc 316841630640, Int.ofNat 201021572819,
    Int.negSucc 61241849176, Int.negSucc 65277184591, Int.ofNat 148060225186, Int.negSucc 174808788116, Int.ofNat 153716248868, Int.negSucc 106527757866, Int.ofNat 56875377030, Int.negSucc 20532931762,
    Int.ofNat 1883776285, Int.ofNat 3335344083, Int.negSucc 2295558312, Int.ofNat 426625613, Int.ofNat 256729198, Int.negSucc 68190222, Int.negSucc 107356830, Int.negSucc 28632434,
    Int.ofNat 236805156, Int.negSucc 227526414, Int.ofNat 5774653, Int.ofNat 193302723, Int.negSucc 207860676, Int.ofNat 58877893, Int.ofNat 91819898, Int.negSucc 126390261,
    Int.ofNat 59055962, Int.ofNat 28438839, Int.negSucc 59990294, Int.ofNat 29651157, Int.ofNat 6470065, Int.negSucc 25970793, Int.ofNat 12690491, Int.ofNat 11319958,
    Int.negSucc 9709722, Int.ofNat 8415096, Int.ofNat 5086019, Int.negSucc 14154519, Int.negSucc 1575921, Int.ofNat 5338380, Int.negSucc 1781641, Int.ofNat 7171859,
    Int.ofNat 8678496, Int.negSucc 18540067, Int.negSucc 13588801, Int.ofNat 14754149, Int.ofNat 6622826, Int.negSucc 8746660, Int.negSucc 409147, Int.ofNat 5933313,
    Int.ofNat 1011650, Int.negSucc 2113968, Int.negSucc 96942, Int.ofNat 737637, Int.negSucc 738226, Int.negSucc 127496, Int.ofNat 289063, Int.negSucc 422803,
    Int.ofNat 122045, Int.ofNat 119747, Int.negSucc 178644, Int.ofNat 93799, Int.negSucc 235, Int.negSucc 35938, Int.ofNat 28300, Int.negSucc 10627,
    Int.ofNat 256, Int.ofNat 2227, Int.negSucc 1430, Int.ofNat 405, Int.ofNat 55, Int.negSucc 130, Int.ofNat 84, Int.negSucc 38
]
]

private def st_HH_ccc5_p5 : List (List Int) := [
  [
    Int.ofNat 165853070225, Int.negSucc 302366448178, Int.ofNat 221426347237, Int.negSucc 107724916338, Int.negSucc 14332617201, Int.ofNat 121734891006, Int.negSucc 198100646598, Int.ofNat 235841702013,
    Int.negSucc 235868997047, Int.ofNat 205795709523, Int.negSucc 157509312041, Int.ofNat 104249276832, Int.negSucc 57460497619, Int.ofNat 24152708535, Int.negSucc 5742663180, Int.negSucc 954272685,
    Int.ofNat 1247234812, Int.ofNat 222901238, Int.negSucc 984472708, Int.ofNat 743198456, Int.negSucc 194283728, Int.negSucc 56412658, Int.negSucc 19587552, Int.ofNat 123280840,
    Int.negSucc 58513494, Int.negSucc 120481713, Int.ofNat 208086381, Int.negSucc 126178476, Int.negSucc 44909077, Int.ofNat 151760745, Int.negSucc 116533615, Int.ofNat 8088777,
    Int.ofNat 78386812, Int.negSucc 80289888, Int.ofNat 19088950, Int.ofNat 26953362, Int.negSucc 41077242, Int.ofNat 16625751, Int.ofNat 11069329, Int.negSucc 6348930,
    Int.ofNat 4256567, Int.ofNat 5556457, Int.negSucc 6757329, Int.negSucc 12421775, Int.ofNat 7553907, Int.ofNat 2662578, Int.negSucc 370016, Int.ofNat 12075972,
    Int.negSucc 6033171, Int.negSucc 21894720, Int.ofNat 4574807, Int.ofNat 16218781, Int.negSucc 4242602, Int.negSucc 7681544, Int.ofNat 4914933, Int.ofNat 5113356,
    Int.negSucc 2116666, Int.negSucc 1602118, Int.ofNat 909930, Int.negSucc 225139, Int.negSucc 200805, Int.ofNat 18456, Int.negSucc 351628, Int.ofNat 212967,
    Int.ofNat 31809, Int.negSucc 174955, Int.ofNat 123662, Int.negSucc 14771, Int.negSucc 38867, Int.ofNat 32963, Int.negSucc 10089, Int.negSucc 2860,
    Int.ofNat 4311, Int.negSucc 1666, Int.negSucc 311, Int.ofNat 829, Int.negSucc 625, Int.ofNat 322, Int.negSucc 130, Int.ofNat 43
],
  [
    Int.ofNat 157872833457, Int.negSucc 307140368825, Int.ofNat 287874564547, Int.negSucc 272450791614, Int.ofNat 271697884719, Int.negSucc 283267287431, Int.ofNat 291379856447, Int.negSucc 276258261917,
    Int.ofNat 226949776961, Int.negSucc 148921914463, Int.ofNat 61791556322, Int.ofNat 11019104738, Int.negSucc 53729065311, Int.ofNat 64255520455, Int.negSucc 52195180910, Int.ofNat 31673003219,
    Int.negSucc 13886268725, Int.ofNat 3591175122, Int.ofNat 89978879, Int.negSucc 370228065, Int.negSucc 70365690, Int.ofNat 179078302, Int.negSucc 61942019, Int.ofNat 14207398,
    Int.negSucc 88531307, Int.ofNat 111489723, Int.negSucc 14402393, Int.negSucc 118858188, Int.ofNat 158323629, Int.negSucc 64250229, Int.negSucc 55731129, Int.ofNat 108575321,
    Int.negSucc 63430487, Int.negSucc 21809235, Int.ofNat 57846615, Int.negSucc 44312833, Int.negSucc 2530773, Int.ofNat 34158802, Int.negSucc 22300796, Int.ofNat 9818446,
    Int.ofNat 7367689, Int.negSucc 12303392, Int.negSucc 1995609, Int.negSucc 5770641, Int.ofNat 7839574, Int.ofNat 1915549, Int.ofNat 2249596, Int.ofNat 5572588,
    Int.negSucc 16058738, Int.negSucc 9021659, Int.ofNat 16428251, Int.ofNat 7221432, Int.negSucc 11407678, Int.negSucc 1678752, Int.ofNat 8957899, Int.ofNat 781195,
    Int.negSucc 3733571, Int.negSucc 38700, Int.ofNat 817424, Int.ofNat 145023, Int.negSucc 667663, Int.negSucc 332822, Int.ofNat 579930, Int.negSucc 221022,
    Int.negSucc 200198, Int.ofNat 257639, Int.negSucc 97263, Int.negSucc 31005, Int.ofNat 53854, Int.negSucc 25755, Int.ofNat 2178, Int.ofNat 4008,
    Int.negSucc 1905, Int.negSucc 387, Int.ofNat 948, Int.negSucc 629, Int.ofNat 257, Int.negSucc 65, Int.ofNat 4, Int.ofNat 5
],
  [
    Int.negSucc 144054631510, Int.ofNat 282955474733, Int.negSucc 265169364385, Int.ofNat 229414512288, Int.negSucc 171315088762, Int.ofNat 92050401591, Int.negSucc 868823053, Int.negSucc 86089189019,
    Int.ofNat 150981475796, Int.negSucc 181078820575, Int.ofNat 174062389822, Int.negSucc 138706264130, Int.ofNat 90785412069, Int.negSucc 46174731187, Int.ofNat 15024830536, Int.ofNat 513563629,
    Int.negSucc 4414346800, Int.ofNat 2827173264, Int.negSucc 533633696, Int.negSucc 479502779, Int.ofNat 369362474, Int.negSucc 13223849, Int.negSucc 105788770, Int.ofNat 20369175,
    Int.ofNat 22265189, Int.ofNat 47477461, Int.negSucc 123281656, Int.ofNat 97974411, Int.ofNat 22810410, Int.negSucc 115099091, Int.ofNat 108577100, Int.negSucc 22484376,
    Int.negSucc 62021626, Int.ofNat 69738376, Int.negSucc 26675569, Int.negSucc 24313732, Int.ofNat 41071362, Int.negSucc 12329515, Int.negSucc 9467064, Int.ofNat 20446933,
    Int.negSucc 14495220, Int.negSucc 7827412, Int.ofNat 5984658, Int.negSucc 5131490, Int.ofNat 7816343, Int.ofNat 2477648, Int.negSucc 2771116, Int.negSucc 2588344,
    Int.negSucc 11791746, Int.ofNat 5830224, Int.ofNat 17213056, Int.negSucc 6200017, Int.negSucc 10898670, Int.ofNat 8195012, Int.ofNat 6579131, Int.negSucc 4392530,
    Int.negSucc 2734037, Int.ofNat 1764702, Int.ofNat 1149959, Int.negSucc 1463267, Int.negSucc 508972, Int.ofNat 1007843, Int.negSucc 385964, Int.negSucc 305036,
    Int.ofNat 387458, Int.negSucc 131435, Int.negSucc 55847, Int.ofNat 74808, Int.negSucc 26947, Int.negSucc 2522, Int.ofNat 4341, Int.ofNat 1350,
    Int.negSucc 3316, Int.ofNat 1975, Int.negSucc 341, Int.negSucc 378, Int.ofNat 421, Int.negSucc 255, Int.ofNat 115, Int.negSucc 42
],
  [
    Int.ofNat 297108001718, Int.negSucc 512516449586, Int.ofNat 292483627827, Int.negSucc 544644960, Int.negSucc 278349247145, Int.ofNat 469422373998, Int.negSucc 531741891163, Int.ofNat 468458404755,
    Int.negSucc 320250114337, Int.ofNat 146008816323, Int.ofNat 536352333, Int.negSucc 88185562790, Int.ofNat 113652324292, Int.negSucc 94851821400, Int.ofNat 57672475638, Int.negSucc 23488292945,
    Int.ofNat 2699556971, Int.ofNat 4679037850, Int.negSucc 4160332305, Int.ofNat 1489077662, Int.ofNat 186838829, Int.negSucc 448539081, Int.ofNat 116355226, Int.ofNat 82845036,
    Int.negSucc 25538829, Int.negSucc 63002002, Int.ofNat 31760797, Int.ofNat 78521978, Int.negSucc 125295035, Int.ofNat 60188262, Int.ofNat 43663320, Int.negSucc 99404404,
    Int.ofNat 61316463, Int.ofNat 9559338, Int.negSucc 51786151, Int.ofNat 46963177, Int.negSucc 1552993, Int.negSucc 22208223, Int.ofNat 23237062, Int.negSucc 11198358,
    Int.negSucc 12545289, Int.ofNat 8450290, Int.negSucc 3255730, Int.ofNat 3162228, Int.ofNat 7571429, Int.negSucc 6300534, Int.negSucc 4273245, Int.negSucc 4413116,
    Int.negSucc 3760492, Int.ofNat 17156100, Int.ofNat 6091603, Int.negSucc 15799934, Int.ofNat 664395, Int.ofNat 12040696, Int.negSucc 1154771, Int.negSucc 6337663,
    Int.ofNat 1176560, Int.ofNat 2882221, Int.negSucc 1847956, Int.negSucc 949892, Int.ofNat 1263192, Int.negSucc 403711, Int.negSucc 337087, Int.ofNat 370900,
    Int.negSucc 98399, Int.negSucc 54461, Int.ofNat 37799, Int.ofNat 9993, Int.negSucc 14253, Int.negSucc 5084, Int.ofNat 15315, Int.negSucc 11550,
    Int.ofNat 3890, Int.ofNat 708, Int.negSucc 1781, Int.ofNat 1280, Int.negSucc 618, Int.ofNat 227, Int.negSucc 65, Int.ofNat 14
],
  [
    Int.negSucc 338161382453, Int.ofNat 566917402767, Int.negSucc 284506937256, Int.negSucc 55061634718, Int.ofNat 319564273493, Int.negSucc 418641315976, Int.ofNat 338364203385, Int.negSucc 137571683101,
    Int.negSucc 87863570841, Int.ofNat 251640335655, Int.negSucc 310778949405, Int.ofNat 273140422015, Int.negSucc 180764181744, Int.ofNat 82553070872, Int.negSucc 11996998552, Int.negSucc 21116634308,
    Int.ofNat 25396360715, Int.negSucc 16325697117, Int.ofNat 6311148201, Int.negSucc 746635930, Int.negSucc 643321365, Int.ofNat 232419654, Int.ofNat 194876726, Int.negSucc 177410785,
    Int.ofNat 18023616, Int.ofNat 24091232, Int.ofNat 42342208, Int.negSucc 66231734, Int.negSucc 5598266, Int.ofNat 84189223, Int.negSucc 98696478, Int.ofNat 26082829,
    Int.ofNat 48039582, Int.negSucc 64614979, Int.ofNat 33538438, Int.ofNat 22846440, Int.negSucc 34747137, Int.ofNat 17069236, Int.ofNat 5669004, Int.negSucc 28664291,
    Int.ofNat 13618108, Int.ofNat 2258521, Int.negSucc 7696632, Int.ofNat 18153804, Int.negSucc 7849738, Int.negSucc 9182317, Int.ofNat 2099622, Int.negSucc 8216909,
    Int.ofNat 8948694, Int.ofNat 16110416, Int.negSucc 11237273, Int.negSucc 10313505, Int.ofNat 12234042, Int.ofNat 6354776, Int.negSucc 8268819, Int.negSucc 2163079,
    Int.ofNat 4460065, Int.negSucc 907505, Int.negSucc 1564617, Int.ofNat 929986, Int.negSucc 218963, Int.negSucc 91168, Int.ofNat 102493, Int.negSucc 87597,
    Int.ofNat 117126, Int.negSucc 121898, Int.ofNat 55434, Int.ofNat 31186, Int.negSucc 68718, Int.ofNat 50613, Int.negSucc 15530, Int.negSucc 6114,
    Int.ofNat 10458, Int.negSucc 6706, Int.ofNat 2534, Int.negSucc 367, Int.negSucc 257, Int.ofNat 255, Int.negSucc 136, Int.ofNat 55
],
  [
    Int.ofNat 17474119701, Int.negSucc 27481356086, Int.ofNat 14898785761, Int.negSucc 19570951219, Int.ofNat 59892810374, Int.negSucc 135420267500, Int.ofNat 223546780651, Int.negSucc 290076863835,
    Int.ofNat 307024107625, Int.negSucc 266914231481, Int.ofNat 185448790815, Int.negSucc 92193185764, Int.ofNat 15599205637, Int.ofNat 28712179110, Int.negSucc 41185875956, Int.ofNat 33198457173,
    Int.negSucc 18550624695, Int.ofNat 6717958983, Int.negSucc 811270092, Int.negSucc 578314273, Int.ofNat 173163408, Int.ofNat 231684914, Int.negSucc 187939208, Int.ofNat 623359,
    Int.ofNat 76673934, Int.negSucc 35456421, Int.ofNat 3914490, Int.negSucc 37135432, Int.ofNat 62087201, Int.negSucc 41722380, Int.negSucc 32907224, Int.ofNat 80457440,
    Int.negSucc 62192303, Int.ofNat 10849794, Int.ofNat 45155640, Int.negSucc 43537363, Int.ofNat 13841849, Int.ofNat 10214907, Int.negSucc 24491066, Int.ofNat 2172446,
    Int.ofNat 13411521, Int.negSucc 9596567, Int.ofNat 7814128, Int.ofNat 9052397, Int.negSucc 19206091, Int.ofNat 2242841, Int.ofNat 1323940, Int.negSucc 3753910,
    Int.ofNat 15442336, Int.negSucc 239679, Int.negSucc 17337722, Int.ofNat 5021808, Int.ofNat 14695243, Int.negSucc 5813600, Int.negSucc 7469051, Int.ofNat 4178128,
    Int.ofNat 1582689, Int.negSucc 1644969, Int.negSucc 369531, Int.ofNat 125783, Int.ofNat 479953, Int.negSucc 417664, Int.negSucc 22130, Int.ofNat 345539,
    Int.negSucc 364559, Int.ofNat 149993, Int.ofNat 80894, Int.negSucc 164538, Int.ofNat 111089, Int.negSucc 24999, Int.negSucc 22657, Int.ofNat 27898,
    Int.negSucc 15745, Int.ofNat 4757, Int.ofNat 252, Int.negSucc 1280, Int.ofNat 917, Int.negSucc 443, Int.ofNat 169, Int.negSucc 53
],
  [
    Int.negSucc 69846160460, Int.ofNat 138988810356, Int.negSucc 141941458134, Int.ofNat 158648190284, Int.negSucc 193275350050, Int.ofNat 235980629208, Int.negSucc 264987467116, Int.ofNat 258130441409,
    Int.negSucc 206553743654, Int.ofNat 121114421800, Int.negSucc 27512747386, Int.negSucc 46741065125, Int.ofNat 85089212073, Int.negSucc 87450466041, Int.ofNat 66518829630, Int.negSucc 38840747643,
    Int.ofNat 16594293533, Int.negSucc 4180161343, Int.negSucc 158440899, Int.ofNat 491563942, Int.ofNat 33140290, Int.negSucc 163295058, Int.negSucc 6939650, Int.ofNat 128466287,
    Int.negSucc 93871983, Int.ofNat 9347304, Int.ofNat 13979979, Int.negSucc 11870114, Int.ofNat 15250121, Int.negSucc 46575668, Int.ofNat 56893634, Int.negSucc 15364650,
    Int.negSucc 33348707, Int.ofNat 65499085, Int.negSucc 39374045, Int.negSucc 10683973, Int.ofNat 34812870, Int.negSucc 36502783, Int.ofNat 5169980, Int.ofNat 18671308,
    Int.negSucc 12296590, Int.ofNat 7008858, Int.ofNat 5876037, Int.negSucc 12682740, Int.negSucc 4804439, Int.ofNat 7410309, Int.negSucc 50993, Int.ofNat 4932209,
    Int.ofNat 5842381, Int.negSucc 15865808, Int.negSucc 5687819, Int.ofNat 18360609, Int.ofNat 1668860, Int.negSucc 11998549, Int.ofNat 571881, Int.ofNat 4693735,
    Int.negSucc 143698, Int.negSucc 2381354, Int.negSucc 81392, Int.ofNat 1499892, Int.negSucc 857402, Int.negSucc 96513, Int.ofNat 546118, Int.negSucc 556019,
    Int.ofNat 268484, Int.ofNat 79640, Int.negSucc 237619, Int.ofNat 176717, Int.negSucc 46486, Int.negSucc 30830, Int.ofNat 40868, Int.negSucc 22555,
    Int.ofNat 6225, Int.ofNat 633, Int.negSucc 1643, Int.ofNat 946, Int.negSucc 329, Int.ofNat 63, Int.ofNat 5, Int.negSucc 10
],
  [
    Int.negSucc 31884842875, Int.ofNat 43931795182, Int.ofNat 8743581032, Int.negSucc 75592089536, Int.ofNat 131491477551, Int.negSucc 153316376148, Int.ofNat 128955805898, Int.negSucc 63115089630,
    Int.negSucc 23754049222, Int.ofNat 103711804084, Int.negSucc 153161032802, Int.ofNat 162209705441, Int.negSucc 136877756167, Int.ofNat 93758631392, Int.negSucc 50805113486, Int.ofNat 19762957596,
    Int.negSucc 3478823131, Int.negSucc 1704989140, Int.ofNat 1564446286, Int.negSucc 376501342, Int.negSucc 137650200, Int.ofNat 53223518, Int.ofNat 91459476, Int.negSucc 74686811,
    Int.negSucc 33504785, Int.ofNat 73958793, Int.negSucc 54154107, Int.ofNat 19282007, Int.negSucc 6155807, Int.ofNat 5131586, Int.ofNat 25958442, Int.negSucc 45305668,
    Int.ofNat 44858707, Int.negSucc 8343635, Int.negSucc 40473754, Int.ofNat 42911604, Int.negSucc 22854701, Int.negSucc 13365030, Int.ofNat 35024413, Int.negSucc 13032408,
    Int.negSucc 2739050, Int.ofNat 12665291, Int.negSucc 15886460, Int.negSucc 7225947, Int.ofNat 11281386, Int.ofNat 2879521, Int.ofNat 1267307, Int.ofNat 6087424,
    Int.negSucc 11398076, Int.negSucc 12767331, Int.ofNat 15258985, Int.ofNat 10339448, Int.negSucc 12269530, Int.negSucc 5948929, Int.ofNat 6413415, Int.ofNat 3449918,
    Int.negSucc 4161526, Int.negSucc 1436660, Int.ofNat 2611196, Int.negSucc 710762, Int.negSucc 368084, Int.ofNat 536099, Int.negSucc 614990, Int.ofNat 441170,
    Int.ofNat 17326, Int.negSucc 325598, Int.ofNat 278445, Int.negSucc 75779, Int.negSucc 52640, Int.ofNat 65462, Int.negSucc 30893, Int.ofNat 3982,
    Int.ofNat 4308, Int.negSucc 3167, Int.ofNat 762, Int.ofNat 352, Int.negSucc 479, Int.ofNat 297, Int.negSucc 134, Int.ofNat 49
]
]

private def st_HH_ccc5_p6 : List (List Int) := [
  [
    Int.ofNat 221998043158, Int.negSucc 398221800078, Int.ofNat 283635138493, Int.negSucc 155805280643, Int.ofNat 72899368330, Int.negSucc 65366577500, Int.ofNat 122681472042, Int.negSucc 202950622444,
    Int.ofNat 258026191350, Int.negSucc 258359649030, Int.ofNat 204518774733, Int.negSucc 121216063573, Int.ofNat 40649827132, Int.ofNat 14090366344, Int.negSucc 36664309674, Int.ofNat 34933576235,
    Int.negSucc 22350222560, Int.ofNat 9921128034, Int.negSucc 2540223466, Int.negSucc 62504187, Int.ofNat 238389501, Int.ofNat 34004420, Int.negSucc 70966159, Int.negSucc 51094938,
    Int.ofNat 88591686, Int.negSucc 29140448, Int.negSucc 30772327, Int.ofNat 49049637, Int.negSucc 24434893, Int.ofNat 23322052, Int.negSucc 18296403, Int.ofNat 1368445,
    Int.ofNat 24494735, Int.negSucc 53049740, Int.ofNat 30720210, Int.ofNat 5704289, Int.negSucc 34011935, Int.ofNat 42358809, Int.negSucc 7105344, Int.negSucc 14490867,
    Int.ofNat 15986639, Int.negSucc 14222487, Int.negSucc 8113532, Int.ofNat 10193826, Int.ofNat 7461361, Int.negSucc 2018936, Int.ofNat 2311538, Int.negSucc 4664873,
    Int.negSucc 13311303, Int.ofNat 9188265, Int.ofNat 14660152, Int.negSucc 7562151, Int.negSucc 12233961, Int.ofNat 4535605, Int.ofNat 8675503, Int.negSucc 4429611,
    Int.negSucc 4178964, Int.ofNat 3164195, Int.ofNat 384635, Int.negSucc 503574, Int.negSucc 133572, Int.negSucc 489290, Int.ofNat 900572, Int.negSucc 279255,
    Int.negSucc 431441, Int.ofNat 492954, Int.negSucc 157906, Int.negSucc 90378, Int.ofNat 120466, Int.negSucc 53115, Int.ofNat 672, Int.ofNat 13264,
    Int.negSucc 8320, Int.ofNat 1932, Int.ofNat 843, Int.negSucc 1137, Int.ofNat 693, Int.negSucc 306, Int.ofNat 108, Int.negSucc 32
],
  [
    Int.negSucc 45936975279, Int.ofNat 100584599713, Int.negSucc 124048655105, Int.ofNat 154417890963, Int.negSucc 179484474020, Int.ofNat 185842797609, Int.negSucc 164009890988, Int.ofNat 113657761745,
    Int.negSucc 45312616937, Int.negSucc 23037662824, Int.ofNat 73486125078, Int.negSucc 95690839613, Int.ofNat 90443201977, Int.negSucc 67551519627, Int.ofNat 39931792616, Int.negSucc 17591634243,
    Int.ofNat 4548330128, Int.ofNat 418367811, Int.negSucc 959609910, Int.ofNat 259565838, Int.ofNat 123046771, Int.negSucc 75455065, Int.negSucc 53689970, Int.ofNat 53721128,
    Int.ofNat 32305617, Int.negSucc 66889847, Int.ofNat 47922953, Int.ofNat 1138143, Int.negSucc 16623145, Int.ofNat 13850361, Int.negSucc 23018908, Int.ofNat 24927288,
    Int.negSucc 28054542, Int.negSucc 1965737, Int.ofNat 35620567, Int.negSucc 36946890, Int.ofNat 23221825, Int.ofNat 15872519, Int.negSucc 33949827, Int.ofNat 16413341,
    Int.negSucc 3858893, Int.negSucc 15748416, Int.ofNat 17290610, Int.ofNat 5679405, Int.negSucc 4579304, Int.ofNat 651621, Int.negSucc 5603011, Int.negSucc 7846615,
    Int.ofNat 6816311, Int.ofNat 12819778, Int.negSucc 1556131, Int.negSucc 14327345, Int.negSucc 794916, Int.ofNat 13158435, Int.negSucc 2080628, Int.negSucc 7768085,
    Int.ofNat 2539111, Int.ofNat 2358176, Int.negSucc 162400, Int.negSucc 1542070, Int.negSucc 366665, Int.ofNat 1823290, Int.negSucc 838695, Int.negSucc 608227,
    Int.ofNat 864178, Int.negSucc 310624, Int.negSucc 133155, Int.ofNat 195182, Int.negSucc 85008, Int.ofNat 896, Int.ofNat 19137, Int.negSucc 10645,
    Int.ofNat 1785, Int.ofNat 1152, Int.negSucc 965, Int.ofNat 308, Int.ofNat 14, Int.negSucc 74, Int.ofNat 49, Int.negSucc 22
],
  [
    Int.ofNat 219400424733, Int.negSucc 388761438976, Int.ofNat 253782238303, Int.negSucc 73731528445, Int.negSucc 101120217504, Int.ofNat 227280474168, Int.negSucc 281324477467, Int.ofNat 264561561964,
    Int.negSucc 198418060978, Int.ofNat 113499450496, Int.negSucc 37650457994, Int.negSucc 12461761792, Int.ofNat 33570796890, Int.negSucc 32704562020, Int.ofNat 21067423945, Int.negSucc 8509275354,
    Int.ofNat 349110804, Int.ofNat 2601895306, Int.negSucc 2244517327, Int.ofNat 910100246, Int.negSucc 7601744, Int.negSucc 182450856, Int.ofNat 37107430, Int.ofNat 93620151,
    Int.negSucc 66555238, Int.negSucc 11566747, Int.ofNat 53955904, Int.negSucc 43486530, Int.ofNat 9100416, Int.negSucc 7620756, Int.ofNat 2658036, Int.ofNat 3379692,
    Int.negSucc 21941032, Int.ofNat 41179013, Int.negSucc 18991867, Int.negSucc 5657788, Int.ofNat 30725019, Int.negSucc 34957498, Int.ofNat 2433457, Int.ofNat 11865204,
    Int.negSucc 18094476, Int.ofNat 14111012, Int.ofNat 11196624, Int.negSucc 9728252, Int.negSucc 911177, Int.negSucc 3693666, Int.negSucc 6726226, Int.ofNat 7386126,
    Int.ofNat 9017744, Int.ofNat 1287537, Int.negSucc 11220182, Int.negSucc 6457819, Int.ofNat 14037548, Int.ofNat 2636572, Int.negSucc 10547268, Int.ofNat 83300,
    Int.ofNat 4826897, Int.ofNat 913662, Int.negSucc 3453503, Int.negSucc 485303, Int.ofNat 3088231, Int.negSucc 1361116, Int.negSucc 1002721, Int.ofNat 1314102,
    Int.negSucc 388789, Int.negSucc 252498, Int.ofNat 276394, Int.negSucc 86581, Int.negSucc 19652, Int.ofNat 25409, Int.negSucc 4602, Int.negSucc 4858,
    Int.ofNat 3555, Int.negSucc 309, Int.negSucc 1140, Int.ofNat 1107, Int.negSucc 648, Int.ofNat 287, Int.negSucc 103, Int.ofNat 31
],
  [
    Int.negSucc 345557363893, Int.ofNat 592000253227, Int.negSucc 334605754411, Int.ofNat 19992826925, Int.ofNat 235870007423, Int.negSucc 352392273856, Int.ofNat 313925011611, Int.negSucc 166926138483,
    Int.negSucc 10137347619, Int.ofNat 145501538767, Int.negSucc 202092746664, Int.ofNat 183652714088, Int.negSucc 121494794244, Int.ofNat 52811920457, Int.negSucc 3280578993, Int.negSucc 19341743295,
    Int.ofNat 21185524468, Int.negSucc 13527755072, Int.ofNat 5460094435, Int.negSucc 881322503, Int.negSucc 404422620, Int.ofNat 210426481, Int.ofNat 98794731, Int.negSucc 98042160,
    Int.negSucc 35386131, Int.ofNat 83017080, Int.negSucc 41376598, Int.negSucc 24870081, Int.ofNat 32929459, Int.negSucc 17754848, Int.ofNat 10166731, Int.negSucc 9107239,
    Int.ofNat 16816670, Int.ofNat 6589933, Int.negSucc 26792797, Int.ofNat 27803487, Int.negSucc 15746905, Int.negSucc 19884663, Int.ofNat 29343667, Int.negSucc 16172126,
    Int.ofNat 2983679, Int.ofNat 20390062, Int.negSucc 18152148, Int.ofNat 460261, Int.ofNat 202223, Int.negSucc 7524136, Int.ofNat 10604151, Int.ofNat 3689817,
    Int.negSucc 684969, Int.negSucc 5586777, Int.negSucc 8896327, Int.ofNat 10811435, Int.ofNat 7247620, Int.negSucc 10495613, Int.negSucc 3937936, Int.ofNat 6623282,
    Int.ofNat 3118601, Int.negSucc 5584253, Int.negSucc 940082, Int.ofNat 4437514, Int.negSucc 1691363, Int.negSucc 1440161, Int.ofNat 1571863, Int.negSucc 302223,
    Int.negSucc 349641, Int.ofNat 237102, Int.negSucc 10580, Int.negSucc 38160, Int.negSucc 4966, Int.ofNat 28258, Int.negSucc 17892, Int.ofNat 1379,
    Int.ofNat 5989, Int.negSucc 5615, Int.ofNat 3006, Int.negSucc 1082, Int.ofNat 230, Int.ofNat 12, Int.negSucc 38, Int.ofNat 21
],
  [
    Int.negSucc 47554890938, Int.ofNat 90243437199, Int.negSucc 72700340918, Int.ofNat 36596642256, Int.ofNat 20080063582, Int.negSucc 89979857194, Int.ofNat 156454625414, Int.negSucc 199956497034,
    Int.ofNat 207149968120, Int.negSucc 177414823853, Int.ofNat 122981675817, Int.negSucc 62834225771, Int.ofNat 14156621159, Int.ofNat 14122470415, Int.negSucc 22671344702, Int.ofNat 18604465531,
    Int.negSucc 10292389911, Int.ofNat 3516101987, Int.negSucc 175748745, Int.negSucc 518805589, Int.ofNat 186071182, Int.ofNat 96518671, Int.negSucc 89954215, Int.negSucc 28477943,
    Int.ofNat 55347281, Int.negSucc 8198139, Int.negSucc 44194422, Int.ofNat 43901486, Int.negSucc 9601833, Int.negSucc 5203910, Int.ofNat 12588550, Int.negSucc 5279079,
    Int.ofNat 11712735, Int.negSucc 21021877, Int.ofNat 6720712, Int.ofNat 6110658, Int.negSucc 25817419, Int.ofNat 24169890, Int.ofNat 2544405, Int.negSucc 14312406,
    Int.ofNat 23061008, Int.negSucc 13603910, Int.negSucc 10545638, Int.ofNat 11294775, Int.negSucc 8322294, Int.ofNat 8209272, Int.ofNat 6749103, Int.negSucc 6541762,
    Int.negSucc 2554233, Int.negSucc 6550469, Int.ofNat 5350236, Int.ofNat 9165726, Int.negSucc 7182530, Int.negSucc 8012135, Int.ofNat 6457710, Int.ofNat 6442228,
    Int.negSucc 7292411, Int.negSucc 2074313, Int.ofNat 5777579, Int.negSucc 1699772, Int.negSucc 1843651, Int.ofNat 1490745, Int.negSucc 45622, Int.negSucc 287259,
    Int.negSucc 51132, Int.ofNat 164310, Int.ofNat 3960, Int.negSucc 135253, Int.ofNat 115082, Int.negSucc 33381, Int.negSucc 19399, Int.ofNat 28429,
    Int.negSucc 17393, Int.ofNat 6171, Int.negSucc 607, Int.negSucc 863, Int.ofNat 751, Int.negSucc 389, Int.ofNat 155, Int.negSucc 51
],
  [
    Int.ofNat 156862451425, Int.negSucc 267319367340, Int.ofNat 142198182959, Int.ofNat 23953041021, Int.negSucc 182047089040, Int.ofNat 287759914292, Int.negSucc 315884041884, Int.ofNat 267741247016,
    Int.negSucc 168425910428, Int.ofNat 55404820790, Int.ofNat 36646208686, Int.negSucc 87735925004, Int.ofNat 96686438469, Int.negSucc 76657755425, Int.ofNat 45981010734, Int.negSucc 19343202218,
    Int.ofNat 3432247029, Int.ofNat 2398481566, Int.negSucc 2446038968, Int.ofNat 881038753, Int.ofNat 99126986, Int.negSucc 229787153, Int.ofNat 22380892, Int.ofNat 76926872,
    Int.negSucc 25642496, Int.negSucc 40101139, Int.ofNat 42750199, Int.ofNat 8435263, Int.negSucc 30574731, Int.ofNat 26057729, Int.negSucc 5279825, Int.negSucc 6954603,
    Int.ofNat 1000023, Int.negSucc 10930044, Int.ofNat 15340271, Int.negSucc 17128798, Int.ofNat 7929762, Int.ofNat 19737876, Int.negSucc 25481632, Int.ofNat 18471662,
    Int.negSucc 3063228, Int.negSucc 19811111, Int.ofNat 17644523, Int.negSucc 6136574, Int.ofNat 2287334, Int.ofNat 9253993, Int.negSucc 8528288, Int.negSucc 1831042,
    Int.negSucc 1476227, Int.ofNat 841012, Int.ofNat 7031515, Int.negSucc 1996004, Int.negSucc 10136581, Int.ofNat 3887595, Int.ofNat 9931544, Int.negSucc 7705107,
    Int.negSucc 4021304, Int.ofNat 6900000, Int.negSucc 1255889, Int.negSucc 2281796, Int.ofNat 1202106, Int.ofNat 241788, Int.negSucc 51611, Int.negSucc 464809,
    Int.ofNat 294121, Int.ofNat 165448, Int.negSucc 332563, Int.ofNat 191461, Int.negSucc 7958, Int.negSucc 68825, Int.ofNat 57855, Int.negSucc 24421,
    Int.ofNat 3122, Int.ofNat 3500, Int.negSucc 3201, Int.ofNat 1596, Int.negSucc 556, Int.ofNat 133, Int.negSucc 13, Int.negSucc 5
],
  [
    Int.negSucc 212481756894, Int.ofNat 368549612133, Int.negSucc 221072171709, Int.ofNat 38516283836, Int.ofNat 112718183990, Int.negSucc 183057564519, Int.ofNat 158365910946, Int.negSucc 61997902555,
    Int.negSucc 59218269920, Int.ofNat 157295720176, Int.negSucc 202509435529, Int.ofNat 191561077651, Int.negSucc 142669536467, Int.ofNat 82478614113, Int.negSucc 32813311218, Int.ofNat 3460772717,
    Int.ofNat 7237165429, Int.negSucc 6948873135, Int.ofNat 3293130957, Int.negSucc 590157631, Int.negSucc 281499263, Int.ofNat 150286840, Int.ofNat 76405615, Int.negSucc 81742948,
    Int.negSucc 2574103, Int.ofNat 38547583, Int.ofNat 504295, Int.negSucc 30755420, Int.ofNat 20398530, Int.ofNat 5448998, Int.negSucc 24140898, Int.ofNat 13674924,
    Int.negSucc 6026505, Int.ofNat 2209952, Int.ofNat 3801466, Int.negSucc 6843540, Int.ofNat 19199225, Int.negSucc 16177541, Int.negSucc 1310717, Int.ofNat 13066395,
    Int.negSucc 22442423, Int.ofNat 12258583, Int.ofNat 7291429, Int.negSucc 10642481, Int.ofNat 10532307, Int.negSucc 4973887, Int.negSucc 7770881, Int.ofNat 5977341,
    Int.ofNat 912037, Int.ofNat 1049328, Int.ofNat 2999141, Int.negSucc 9075142, Int.negSucc 548407, Int.ofNat 12513148, Int.negSucc 6482609, Int.negSucc 6438197,
    Int.ofNat 7400331, Int.negSucc 195358, Int.negSucc 2698166, Int.ofNat 557042, Int.ofNat 657605, Int.ofNat 361888, Int.negSucc 1042505, Int.ofNat 382050,
    Int.ofNat 467436, Int.negSucc 598995, Int.ofNat 232673, Int.ofNat 84577, Int.negSucc 154771, Int.ofNat 85766, Int.negSucc 14128, Int.negSucc 14267,
    Int.ofNat 13696, Int.negSucc 6009, Int.ofNat 971, Int.ofNat 688, Int.negSucc 731, Int.ofNat 414, Int.negSucc 176, Int.ofNat 62
],
  [
    Int.ofNat 273280326410, Int.negSucc 484568768678, Int.ofNat 328348154514, Int.negSucc 150897673716, Int.ofNat 29224994165, Int.negSucc 5204170240, Int.ofNat 68142559799, Int.negSucc 166831659699,
    Int.ofNat 241020745372, Int.negSucc 252775219273, Int.ofNat 200767625597, Int.negSucc 113220711609, Int.ofNat 27526805199, Int.ofNat 29475049809, Int.negSucc 50617013033, Int.ofNat 45058460373,
    Int.negSucc 28251435523, Int.ofNat 12582449354, Int.negSucc 3355854432, Int.ofNat 24209911, Int.ofNat 299456443, Int.ofNat 41768461, Int.negSucc 125018531, Int.ofNat 17989040,
    Int.ofNat 50533942, Int.negSucc 23499688, Int.negSucc 18397907, Int.ofNat 10269160, Int.ofNat 13638434, Int.negSucc 27633780, Int.ofNat 11857891, Int.ofNat 7762127,
    Int.negSucc 11286647, Int.ofNat 13988695, Int.negSucc 8955620, Int.ofNat 9449277, Int.negSucc 5312914, Int.negSucc 10736441, Int.ofNat 14895492, Int.negSucc 13779023,
    Int.ofNat 2960895, Int.ofNat 13173558, Int.negSucc 10713579, Int.ofNat 2719191, Int.ofNat 2507097, Int.negSucc 10494511, Int.ofNat 4795718, Int.ofNat 5620713,
    Int.negSucc 4922894, Int.ofNat 5368976, Int.negSucc 4584644, Int.negSucc 5532165, Int.ofNat 13175605, Int.negSucc 3906543, Int.negSucc 8542892, Int.ofNat 7060114,
    Int.ofNat 1216003, Int.negSucc 2905716, Int.negSucc 488430, Int.ofNat 1295722, Int.ofNat 866547, Int.negSucc 1862997, Int.ofNat 621577, Int.ofNat 787021,
    Int.negSucc 963066, Int.ofNat 346829, Int.ofNat 159894, Int.negSucc 256323, Int.ofNat 133920, Int.negSucc 16337, Int.negSucc 27106, Int.ofNat 23803,
    Int.negSucc 10320, Int.ofNat 1944, Int.ofNat 769, Int.negSucc 907, Int.ofNat 494, Int.negSucc 195, Int.ofNat 61, Int.negSucc 15
]
]

private def st_HH_ccc5_p7 : List (List Int) := [
  [
    Int.ofNat 57945191508, Int.negSucc 95221583114, Int.ofNat 38502165678, Int.ofNat 39159088834, Int.negSucc 115774439750, Int.ofNat 168146956499, Int.negSucc 179613314647, Int.ofNat 146721141298,
    Int.negSucc 81249494915, Int.ofNat 5583731043, Int.ofNat 56653573507, Int.negSucc 90116391273, Int.ofNat 92537313857, Int.negSucc 72952475655, Int.ofNat 45238060089, Int.negSucc 21083020946,
    Int.ofNat 6060781686, Int.ofNat 223781825, Int.negSucc 1241841733, Int.ofNat 508159989, Int.ofNat 75037160, Int.negSucc 133881126, Int.negSucc 7168257, Int.ofNat 67366483,
    Int.negSucc 30958070, Int.negSucc 15040829, Int.ofNat 9535949, Int.ofNat 10584323, Int.negSucc 14983013, Int.negSucc 591967, Int.ofNat 18338237, Int.negSucc 15140320,
    Int.ofNat 8189212, Int.ofNat 495724, Int.negSucc 4617422, Int.ofNat 4360063, Int.negSucc 10333128, Int.ofNat 7536318, Int.ofNat 451940, Int.negSucc 7475533,
    Int.ofNat 13497413, Int.negSucc 5093244, Int.negSucc 7635977, Int.ofNat 10875100, Int.negSucc 9789978, Int.ofNat 58756, Int.ofNat 11345509, Int.negSucc 10355835,
    Int.ofNat 3807672, Int.ofNat 2135214, Int.negSucc 9269154, Int.ofNat 11184223, Int.negSucc 369404, Int.negSucc 9672476, Int.ofNat 5713243, Int.ofNat 2689050,
    Int.negSucc 2698934, Int.negSucc 1823892, Int.ofNat 1956343, Int.ofNat 1507677, Int.negSucc 2824656, Int.ofNat 908274, Int.ofNat 1143489, Int.negSucc 1378521,
    Int.ofNat 485354, Int.ofNat 231990, Int.negSucc 358760, Int.ofNat 182510, Int.negSucc 21290, Int.negSucc 34632, Int.ofNat 28852, Int.negSucc 11993,
    Int.ofNat 2667, Int.negSucc 86, Int.negSucc 13, Int.negSucc 173, Int.ofNat 189, Int.negSucc 118, Int.ofNat 55, Int.negSucc 20
],
  [
    Int.negSucc 153835134441, Int.ofNat 269300180934, Int.negSucc 170999151481, Int.ofNat 54749488678, Int.ofNat 33004300347, Int.negSucc 63024112676, Int.ofNat 34762157070, Int.ofNat 27291273353,
    Int.negSucc 88684508764, Int.ofNat 122367791893, Int.negSucc 119207897718, Int.ofNat 87844726176, Int.negSucc 46193297423, Int.ofNat 10934561809, Int.ofNat 9371785938, Int.negSucc 15110307723,
    Int.ofNat 12010560031, Int.negSucc 6389090051, Int.ofNat 2131394048, Int.negSucc 201835509, Int.negSucc 167427404, Int.ofNat 19906444, Int.ofNat 67836046, Int.negSucc 33403989,
    Int.negSucc 17926069, Int.ofNat 20985204, Int.negSucc 509557, Int.negSucc 3037319, Int.negSucc 5981761, Int.ofNat 16957898, Int.negSucc 10969619, Int.negSucc 339351,
    Int.ofNat 5708828, Int.negSucc 8464761, Int.ofNat 3886532, Int.negSucc 3594070, Int.ofNat 1763402, Int.ofNat 4476620, Int.negSucc 4466886, Int.ofNat 3804580,
    Int.ofNat 2847464, Int.negSucc 10926074, Int.ofNat 7309006, Int.ofNat 8426, Int.negSucc 7510860, Int.ofNat 13859220, Int.negSucc 7807810, Int.negSucc 2595791,
    Int.ofNat 7401052, Int.negSucc 10197552, Int.ofNat 6889307, Int.ofNat 3073140, Int.negSucc 9249576, Int.ofNat 3573406, Int.ofNat 3714059, Int.negSucc 1902214,
    Int.negSucc 3235041, Int.ofNat 2401710, Int.ofNat 2346635, Int.negSucc 3882107, Int.ofNat 1172177, Int.ofNat 1616457, Int.negSucc 1905883, Int.ofNat 647457,
    Int.ofNat 357142, Int.negSucc 522577, Int.ofNat 255885, Int.negSucc 17165, Int.negSucc 61586, Int.ofNat 47264, Int.negSucc 17948, Int.ofNat 2340,
    Int.ofNat 1508, Int.negSucc 1073, Int.ofNat 267, Int.ofNat 62, Int.negSucc 98, Int.ofNat 57, Int.negSucc 24, Int.ofNat 8
],
  [
    Int.ofNat 28198730569, Int.negSucc 53615364329, Int.ofNat 47323519490, Int.negSucc 42193930981, Int.ofNat 42176820015, Int.negSucc 47548965086, Int.ofNat 54466984888, Int.negSucc 57216025488,
    Int.ofNat 51707659129, Int.negSucc 37875452003, Int.ofNat 19641315871, Int.negSucc 2629208126, Int.negSucc 8723652128, Int.ofNat 12985194082, Int.negSucc 11657571380, Int.ofNat 7691384892,
    Int.negSucc 3754080983, Int.ofNat 1206817736, Int.negSucc 128993933, Int.negSucc 78349466, Int.ofNat 10245946, Int.ofNat 28550688, Int.negSucc 7495135, Int.negSucc 16703219,
    Int.ofNat 17762786, Int.negSucc 4323729, Int.ofNat 1887039, Int.negSucc 3685940, Int.ofNat 5908120, Int.negSucc 1271170, Int.negSucc 5993765, Int.ofNat 5542205,
    Int.negSucc 4083462, Int.negSucc 1436433, Int.ofNat 3664702, Int.negSucc 2790592, Int.ofNat 3488251, Int.ofNat 1156780, Int.negSucc 5368784, Int.ofNat 8689978,
    Int.negSucc 9774794, Int.ofNat 1734717, Int.ofNat 7805684, Int.negSucc 12631270, Int.ofNat 12583616, Int.negSucc 3193713, Int.negSucc 7297109, Int.ofNat 10721029,
    Int.negSucc 8589914, Int.ofNat 1817645, Int.ofNat 5081052, Int.negSucc 7051497, Int.ofNat 1108131, Int.ofNat 3765627, Int.negSucc 333459, Int.negSucc 4526138,
    Int.ofNat 2390696, Int.ofNat 3392720, Int.negSucc 4898554, Int.ofNat 1353044, Int.ofNat 2144388, Int.negSucc 2472923, Int.ofNat 828601, Int.ofNat 492698,
    Int.negSucc 711260, Int.ofNat 346857, Int.negSucc 16446, Int.negSucc 93062, Int.ofNat 70584, Int.negSucc 26292, Int.ofNat 2417, Int.ofNat 3428,
    Int.negSucc 2476, Int.ofNat 896, Int.negSucc 136, Int.negSucc 56, Int.ofNat 54, Int.negSucc 26, Int.ofNat 9, Int.negSucc 2
],
  [
    Int.negSucc 10172686248, Int.ofNat 20011620312, Int.negSucc 19123320882, Int.ofNat 17880961189, Int.negSucc 16303976406, Int.ofNat 14097697179, Int.negSucc 10847909560, Int.ofNat 6420618789,
    Int.negSucc 1284313613, Int.negSucc 3554283554, Int.ofNat 6972870087, Int.negSucc 8298932963, Int.ofNat 7608908934, Int.negSucc 5645022017, Int.ofNat 3375581812, Int.negSucc 1558085917,
    Int.ofNat 484040267, Int.negSucc 49066249, Int.negSucc 33901963, Int.ofNat 10755471, Int.ofNat 3761036, Int.ofNat 4830332, Int.negSucc 10932942, Int.ofNat 9240394,
    Int.negSucc 1617927, Int.negSucc 1043989, Int.ofNat 585407, Int.negSucc 1295819, Int.ofNat 1940835, Int.negSucc 4343599, Int.ofNat 2152305, Int.ofNat 344784,
    Int.negSucc 1869223, Int.ofNat 2564480, Int.ofNat 760933, Int.negSucc 2456438, Int.ofNat 4797338, Int.negSucc 6539609, Int.ofNat 3910201, Int.negSucc 483003,
    Int.negSucc 5926623, Int.ofNat 11209630, Int.negSucc 9502756, Int.ofNat 4145933, Int.ofNat 3691993, Int.negSucc 10171900, Int.ofNat 8921150, Int.negSucc 3404329,
    Int.negSucc 1617721, Int.ofNat 4862511, Int.negSucc 3741024, Int.negSucc 768385, Int.ofNat 2496142, Int.ofNat 1833375, Int.negSucc 5338593, Int.ofNat 1677371,
    Int.ofNat 4637886, Int.negSucc 5706764, Int.ofNat 1323287, Int.ofNat 2732264, Int.negSucc 3023229, Int.ofNat 989749, Int.ofNat 642304, Int.negSucc 914148,
    Int.ofNat 448157, Int.negSucc 17858, Int.negSucc 128060, Int.ofNat 98062, Int.negSucc 36870, Int.ofNat 2969, Int.ofNat 5617, Int.negSucc 4214,
    Int.ofNat 1723, Int.negSucc 418, Int.ofNat 12, Int.ofNat 45, Int.negSucc 27, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.negSucc 255855486, Int.ofNat 623294108, Int.negSucc 951205741, Int.ofNat 1464923953, Int.negSucc 2135830457, Int.ofNat 2912621999, Int.negSucc 3711989944, Int.ofNat 4384379500,
    Int.negSucc 4753553250, Int.ofNat 4670673129, Int.negSucc 4109241823, Int.ofNat 3186919213, Int.negSucc 2136314286, Int.ofNat 1197891970, Int.negSucc 528860760, Int.ofNat 158200928,
    Int.negSucc 12167080, Int.negSucc 14036711, Int.ofNat 7112506, Int.negSucc 829127, Int.ofNat 2901915, Int.negSucc 3042072, Int.ofNat 1216632, Int.ofNat 1248743,
    Int.negSucc 2584279, Int.ofNat 484447, Int.negSucc 550246, Int.negSucc 1383872, Int.ofNat 1261736, Int.negSucc 2330522, Int.ofNat 3079166, Int.negSucc 570988,
    Int.negSucc 1008109, Int.ofNat 5666075, Int.negSucc 7489210, Int.ofNat 7376397, Int.negSucc 6041290, Int.negSucc 120222, Int.ofNat 5054018, Int.negSucc 9952709,
    Int.ofNat 11638620, Int.negSucc 6648658, Int.ofNat 52873, Int.ofNat 6394022, Int.negSucc 10060650, Int.ofNat 6318687, Int.negSucc 1317983, Int.negSucc 2302574,
    Int.ofNat 3718323, Int.negSucc 630014, Int.negSucc 1160099, Int.negSucc 14915, Int.ofNat 4069800, Int.negSucc 5285239, Int.ofNat 169616, Int.ofNat 5966734,
    Int.negSucc 6128378, Int.ofNat 976219, Int.ofNat 3371442, Int.negSucc 3492371, Int.ofNat 1085401, Int.ofNat 811717, Int.negSucc 1118143, Int.ofNat 549178,
    Int.negSucc 18522, Int.negSucc 165541, Int.ofNat 128398, Int.negSucc 49156, Int.ofNat 3949, Int.ofNat 8012, Int.negSucc 6250, Int.ofNat 2741,
    Int.negSucc 785, Int.ofNat 110, Int.ofNat 28, Int.negSucc 26, Int.ofNat 11, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1416476812, Int.negSucc 2832707486, Int.ofNat 2828400849, Int.negSucc 2809862510, Int.ofNat 2761768131, Int.negSucc 2664369345, Int.ofNat 2497427087, Int.negSucc 2244276233,
    Int.ofNat 1904349763, Int.negSucc 1497490124, Int.ofNat 1069724707, Int.negSucc 675068984, Int.ofNat 363861637, Int.negSucc 156324362, Int.ofNat 47311975, Int.negSucc 5024471,
    Int.negSucc 1807245, Int.negSucc 243665, Int.ofNat 1998890, Int.negSucc 1518899, Int.ofNat 617610, Int.negSucc 833907, Int.negSucc 90021, Int.ofNat 541361,
    Int.negSucc 2436890, Int.ofNat 3069219, Int.negSucc 3352871, Int.ofNat 3093105, Int.negSucc 1511468, Int.ofNat 317830, Int.ofNat 2535394, Int.negSucc 4611148,
    Int.ofNat 5916804, Int.negSucc 6158072, Int.ofNat 3493707, Int.negSucc 685629, Int.negSucc 3229906, Int.ofNat 6399235, Int.negSucc 6649614, Int.ofNat 5582561,
    Int.negSucc 1554710, Int.negSucc 2717065, Int.ofNat 4496846, Int.negSucc 4691387, Int.ofNat 2418346, Int.ofNat 239055, Int.negSucc 399534, Int.negSucc 294795,
    Int.ofNat 544961, Int.ofNat 323940, Int.negSucc 3154035, Int.ofNat 5621367, Int.negSucc 4088879, Int.negSucc 1998436, Int.ofNat 7145202, Int.negSucc 6003285,
    Int.ofNat 261789, Int.ofNat 4025057, Int.negSucc 3813499, Int.ofNat 1073054, Int.ofNat 1004940, Int.negSucc 1308287, Int.ofNat 637246, Int.negSucc 14438,
    Int.negSucc 204451, Int.ofNat 159823, Int.negSucc 62265, Int.ofNat 5180, Int.ofNat 10555, Int.negSucc 8521, Int.ofNat 3921, Int.negSucc 1231,
    Int.ofNat 237, Int.ofNat 2, Int.negSucc 23, Int.ofNat 11, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 595234736, Int.ofNat 1178072909, Int.negSucc 1138677653, Int.ofNat 1074385425, Int.negSucc 983518945, Int.ofNat 870038566, Int.negSucc 735683830, Int.ofNat 589686780,
    Int.negSucc 440104422, Int.ofNat 301573005, Int.negSucc 184022459, Int.ofNat 97417636, Int.negSucc 41731024, Int.ofNat 13280629, Int.negSucc 2276244, Int.negSucc 77990,
    Int.negSucc 195086, Int.negSucc 465356, Int.ofNat 882207, Int.negSucc 2371323, Int.ofNat 2591196, Int.negSucc 3580301, Int.ofNat 3653212, Int.negSucc 3540663,
    Int.ofNat 2960695, Int.negSucc 868497, Int.negSucc 561028, Int.ofNat 3575957, Int.negSucc 5101725, Int.ofNat 6779742, Int.negSucc 7151993, Int.ofNat 5277526,
    Int.negSucc 3234106, Int.negSucc 1338145, Int.ofNat 4547793, Int.negSucc 7110994, Int.ofNat 8145309, Int.negSucc 5558458, Int.ofNat 2779494, Int.ofNat 1564736,
    Int.negSucc 4709094, Int.ofNat 4835212, Int.negSucc 4110161, Int.ofNat 1979861, Int.negSucc 59389, Int.ofNat 792350, Int.negSucc 526062, Int.negSucc 526804,
    Int.ofNat 2400530, Int.negSucc 5891448, Int.ofNat 5779211, Int.negSucc 1740010, Int.negSucc 4452276, Int.ofNat 7862979, Int.negSucc 5232284, Int.negSucc 786655,
    Int.ofNat 4621457, Int.negSucc 3925470, Int.ofNat 923413, Int.ofNat 1219856, Int.negSucc 1468421, Int.ofNat 699405, Int.negSucc 1367, Int.negSucc 243642,
    Int.ofNat 190235, Int.negSucc 75029, Int.ofNat 6369, Int.ofNat 13191, Int.negSucc 10937, Int.ofNat 5219, Int.negSucc 1741, Int.ofNat 390,
    Int.negSucc 32, Int.negSucc 18, Int.ofNat 11, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 152465251, Int.negSucc 299477021, Int.ofNat 283667502, Int.negSucc 258331710, Int.ofNat 225309950, Int.negSucc 186929438, Int.ofNat 146081890, Int.negSucc 106242642,
    Int.ofNat 70263113, Int.negSucc 41220139, Int.ofNat 19742489, Int.negSucc 6573220, Int.negSucc 867257, Int.ofNat 3531693, Int.negSucc 4847810, Int.ofNat 4804890,
    Int.negSucc 5294878, Int.ofNat 5107129, Int.negSucc 5019913, Int.ofNat 4316995, Int.negSucc 3188006, Int.ofNat 1894009, Int.ofNat 169612, Int.negSucc 1969737,
    Int.ofNat 4342139, Int.negSucc 6030505, Int.ofNat 7321423, Int.negSucc 7801163, Int.ofNat 6835971, Int.negSucc 5273490, Int.ofNat 2178378, Int.ofNat 1057763,
    Int.negSucc 4212618, Int.ofNat 6868664, Int.negSucc 7447134, Int.ofNat 7070274, Int.negSucc 4764323, Int.ofNat 1539589, Int.ofNat 1172784, Int.negSucc 3969780,
    Int.ofNat 4913345, Int.negSucc 4897128, Int.ofNat 4545865, Int.negSucc 3043033, Int.ofNat 1435849, Int.ofNat 670835, Int.negSucc 4052607, Int.ofNat 6383771,
    Int.negSucc 6586416, Int.ofNat 4195466, Int.ofNat 1406746, Int.negSucc 6644915, Int.ofNat 7824263, Int.negSucc 3822215, Int.negSucc 2044204, Int.ofNat 5061059,
    Int.negSucc 3783724, Int.ofNat 629113, Int.ofNat 1444979, Int.negSucc 1582233, Int.ofNat 724453, Int.ofNat 24051, Int.negSucc 281714, Int.ofNat 217371,
    Int.negSucc 86132, Int.ofNat 7146, Int.ofNat 15876, Int.negSucc 13391, Int.ofNat 6570, Int.negSucc 2291, Int.ofNat 563, Int.negSucc 74,
    Int.negSucc 10, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_ccc5_p8 : List (List Int) := [
  [
    Int.negSucc 25715104, Int.ofNat 49926063, Int.negSucc 46097952, Int.ofNat 39808607, Int.negSucc 32254657, Int.ofNat 23654695, Int.negSucc 15445674, Int.ofNat 7795647,
    Int.negSucc 1913663, Int.negSucc 2542494, Int.ofNat 4962703, Int.negSucc 6262024, Int.ofNat 6264587, Int.negSucc 5902217, Int.ofNat 4966959, Int.negSucc 3914777,
    Int.ofNat 2531909, Int.negSucc 883907, Int.negSucc 879281, Int.ofNat 2933762, Int.negSucc 4707277, Int.ofNat 6587261, Int.negSucc 7753189, Int.ofNat 8635736,
    Int.negSucc 8486328, Int.ofNat 7633655, Int.negSucc 5826306, Int.ofNat 3252051, Int.negSucc 325879, Int.negSucc 2846852, Int.ofNat 5438576, Int.negSucc 7365106,
    Int.ofNat 7996859, Int.negSucc 7405818, Int.ofNat 5634632, Int.negSucc 2985044, Int.ofNat 35353, Int.ofNat 2903144, Int.negSucc 5174640, Int.ofNat 6665981,
    Int.negSucc 6955766, Int.ofNat 5912418, Int.negSucc 3487672, Int.negSucc 184124, Int.ofNat 4438860, Int.negSucc 7580357, Int.ofNat 8599097, Int.negSucc 6132904,
    Int.ofNat 710458, Int.ofNat 4668126, Int.negSucc 8002761, Int.ofNat 6858248, Int.negSucc 1914744, Int.negSucc 3311147, Int.ofNat 5237288, Int.negSucc 3372269,
    Int.ofNat 209672, Int.ofNat 1658789, Int.negSucc 1634932, Int.ofNat 704936, Int.ofNat 63252, Int.negSucc 316868, Int.ofNat 239016, Int.negSucc 94290,
    Int.ofNat 7134, Int.ofNat 18563, Int.negSucc 15762, Int.ofNat 7897, Int.negSucc 2849, Int.ofNat 747, Int.negSucc 122, Int.negSucc 0,
    Int.ofNat 8, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 38922, Int.negSucc 5038, Int.negSucc 923658, Int.ofNat 1544588, Int.negSucc 2915216, Int.ofNat 3647732, Int.negSucc 4760143, Int.ofNat 4950444,
    Int.negSucc 5247941, Int.ofNat 4604933, Int.negSucc 3972637, Int.ofNat 2672574, Int.negSucc 1330097, Int.negSucc 267599, Int.ofNat 2060116, Int.negSucc 3648256,
    Int.ofNat 5591453, Int.negSucc 6836207, Int.ofNat 8402199, Int.negSucc 8905734, Int.ofNat 9396828, Int.negSucc 8879731, Int.ofNat 7750116, Int.negSucc 6254970,
    Int.ofNat 3565836, Int.negSucc 1557268, Int.negSucc 1697390, Int.ofNat 3508463, Int.negSucc 5709696, Int.ofNat 6767276, Int.negSucc 6716695, Int.ofNat 6824757,
    Int.negSucc 4805589, Int.ofNat 3849703, Int.negSucc 1376732, Int.negSucc 922426, Int.ofNat 2718059, Int.negSucc 5772442, Int.ofNat 6666930, Int.negSucc 7606742,
    Int.ofNat 6546554, Int.negSucc 2662401, Int.negSucc 1645771, Int.ofNat 6721608, Int.negSucc 10269064, Int.ofNat 8543767, Int.negSucc 4486285, Int.negSucc 2026835,
    Int.ofNat 8178504, Int.negSucc 8109025, Int.ofNat 5006253, Int.ofNat 219792, Int.negSucc 4354369, Int.ofNat 5066581, Int.negSucc 2713303, Int.negSucc 289122,
    Int.ofNat 1832389, Int.negSucc 1615553, Int.ofNat 638724, Int.ofNat 115018, Int.negSucc 346868, Int.ofNat 253222, Int.negSucc 98434, Int.ofNat 6027,
    Int.ofNat 21194, Int.negSucc 17924, Int.ofNat 9119, Int.negSucc 3378, Int.ofNat 930, Int.negSucc 173, Int.ofNat 10, Int.ofNat 6,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 271671, Int.ofNat 766103, Int.negSucc 572702, Int.ofNat 871911, Int.negSucc 754304, Int.ofNat 1243510, Int.negSucc 1283648, Int.ofNat 2048313,
    Int.negSucc 2274556, Int.ofNat 3285366, Int.negSucc 3632859, Int.ofNat 4731166, Int.negSucc 5073132, Int.ofNat 6008661, Int.negSucc 6191257, Int.ofNat 6654291,
    Int.negSucc 6496769, Int.ofNat 6180433, Int.negSucc 5507690, Int.ofNat 4271076, Int.negSucc 3016630, Int.ofNat 1089636, Int.ofNat 578560, Int.negSucc 2511704,
    Int.ofNat 4118334, Int.negSucc 5146686, Int.ofNat 6009489, Int.negSucc 5576559, Int.ofNat 5143286, Int.negSucc 3595803, Int.ofNat 1886123, Int.negSucc 314634,
    Int.negSucc 1875410, Int.ofNat 2679558, Int.negSucc 4133777, Int.ofNat 4415504, Int.negSucc 4225905, Int.ofNat 4218559, Int.negSucc 2292756, Int.ofNat 876278,
    Int.ofNat 1884073, Int.negSucc 4919571, Int.ofNat 6340769, Int.negSucc 6835983, Int.ofNat 4492021, Int.ofNat 444545, Int.negSucc 4764714, Int.ofNat 7741044,
    Int.negSucc 7322299, Int.ofNat 2545373, Int.ofNat 2231626, Int.negSucc 4964422, Int.ofNat 4517877, Int.negSucc 1870267, Int.negSucc 802057, Int.ofNat 1935185,
    Int.negSucc 1519490, Int.ofNat 529836, Int.ofNat 175321, Int.negSucc 369175, Int.ofNat 258540, Int.negSucc 97882, Int.ofNat 3661, Int.ofNat 23690,
    Int.negSucc 19757, Int.ofNat 10153, Int.negSucc 3843, Int.ofNat 1099, Int.negSucc 223, Int.ofNat 23, Int.ofNat 3, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 4738285, Int.negSucc 9173048, Int.ofNat 9459448, Int.negSucc 9138369, Int.ofNat 9382151, Int.negSucc 9020268, Int.ofNat 9155668, Int.negSucc 8703247,
    Int.ofNat 8613524, Int.negSucc 8001184, Int.ofNat 7532569, Int.negSucc 6698284, Int.ofNat 5707171, Int.negSucc 4633257, Int.ofNat 3061147, Int.negSucc 1804216,
    Int.negSucc 230054, Int.ofNat 1527682, Int.negSucc 3652047, Int.ofNat 4785097, Int.negSucc 6393622, Int.ofNat 7156133, Int.negSucc 7604516, Int.ofNat 7850925,
    Int.negSucc 6815653, Int.ofNat 6451754, Int.negSucc 4253974, Int.ofNat 3153994, Int.negSucc 707688, Int.negSucc 1253105, Int.ofNat 3001670, Int.negSucc 5509803,
    Int.ofNat 6164498, Int.negSucc 7819362, Int.ofNat 7324594, Int.negSucc 5995173, Int.ofNat 3929585, Int.ofNat 744985, Int.negSucc 4360009, Int.ofNat 8465857,
    Int.negSucc 10696054, Int.ofNat 9023793, Int.negSucc 5549229, Int.negSucc 391189, Int.ofNat 7001981, Int.negSucc 8976432, Int.ofNat 8967646, Int.negSucc 5071225,
    Int.negSucc 1349265, Int.ofNat 3774739, Int.negSucc 5012073, Int.ofNat 3630771, Int.negSucc 941242, Int.negSucc 1256634, Int.ofNat 1942188, Int.negSucc 1350544,
    Int.ofNat 388246, Int.ofNat 237812, Int.negSucc 381273, Int.ofNat 254219, Int.negSucc 92455, Int.ofNat 62, Int.ofNat 25944, Int.negSucc 21154,
    Int.ofNat 10931, Int.negSucc 4208, Int.ofNat 1241, Int.negSucc 270, Int.ofNat 36, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4876793, Int.ofNat 9281575, Int.negSucc 9608260, Int.ofNat 8952929, Int.negSucc 9134599, Int.ofNat 8232200, Int.negSucc 8227002, Int.ofNat 7010370,
    Int.negSucc 6740282, Int.ofNat 5176771, Int.negSucc 4550623, Int.ofNat 2694152, Int.negSucc 1652664, Int.negSucc 306895, Int.ofNat 1725561, Int.negSucc 3451159,
    Int.ofNat 5041433, Int.negSucc 6123063, Int.ofNat 7479469, Int.negSucc 7620161, Int.ofNat 8205975, Int.negSucc 7458850, Int.ofNat 6822416, Int.negSucc 5683851,
    Int.ofNat 3778944, Int.negSucc 2897420, Int.ofNat 311099, Int.ofNat 160810, Int.negSucc 2357183, Int.ofNat 3128946, Int.negSucc 3988777, Int.ofNat 5773847,
    Int.negSucc 5098290, Int.ofNat 6776397, Int.negSucc 5022919, Int.ofNat 3549180, Int.negSucc 1179466, Int.negSucc 4198425, Int.ofNat 6415461, Int.negSucc 9986069,
    Int.ofNat 9700406, Int.negSucc 5278119, Int.ofNat 626562, Int.ofNat 6070709, Int.negSucc 10498449, Int.ofNat 8082301, Int.negSucc 4916280, Int.negSucc 1117936,
    Int.ofNat 6648635, Int.negSucc 4485879, Int.ofNat 2514480, Int.negSucc 42509, Int.negSucc 1587871, Int.ofNat 1840889, Int.negSucc 1121699, Int.ofNat 228589,
    Int.ofNat 294896, Int.negSucc 381134, Int.ofNat 240351, Int.negSucc 82527, Int.negSucc 4537, Int.ofNat 27824, Int.negSucc 22029, Int.ofNat 11400,
    Int.negSucc 4448, Int.ofNat 1345, Int.negSucc 308, Int.ofNat 48, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 885884, Int.negSucc 1671379, Int.ofNat 1668589, Int.negSucc 1432701, Int.ofNat 1353516, Int.negSucc 948468, Int.ofNat 815225, Int.negSucc 217424,
    Int.ofNat 52744, Int.ofNat 731580, Int.negSucc 898259, Int.ofNat 1807775, Int.negSucc 1934874, Int.ofNat 2832693, Int.negSucc 2866396, Int.ofNat 3544258,
    Int.negSucc 3427216, Int.ofNat 3658474, Int.negSucc 3347437, Int.ofNat 2998316, Int.negSucc 2484494, Int.ofNat 1646279, Int.negSucc 968616, Int.ofNat 7187,
    Int.ofNat 743479, Int.negSucc 1344669, Int.ofNat 2017185, Int.negSucc 2016390, Int.ofNat 2380224, Int.negSucc 2047796, Int.ofNat 1818597, Int.negSucc 1667349,
    Int.ofNat 693480, Int.negSucc 700038, Int.negSucc 689288, Int.ofNat 1286088, Int.negSucc 2129247, Int.ofNat 3399062, Int.negSucc 2691928, Int.ofNat 2707369,
    Int.negSucc 638617, Int.negSucc 1866463, Int.ofNat 3365061, Int.negSucc 4860586, Int.ofNat 3817014, Int.negSucc 735255, Int.negSucc 1754151, Int.ofNat 4078119,
    Int.negSucc 4275193, Int.ofNat 1326148, Int.ofNat 714332, Int.negSucc 1752071, Int.ofNat 1635542, Int.negSucc 854066, Int.ofNat 67921, Int.ofNat 339148,
    Int.negSucc 367700, Int.ofNat 217918, Int.negSucc 68974, Int.negSucc 9732, Int.ofNat 29188, Int.negSucc 22329, Int.ofNat 11533, Int.negSucc 4547,
    Int.ofNat 1405, Int.negSucc 335, Int.ofNat 58, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2667882, Int.negSucc 5070052, Int.ofNat 5312030, Int.negSucc 5019085, Int.ofNat 5218906, Int.negSucc 4879324, Int.ofNat 4993248, Int.negSucc 4580607,
    Int.ofNat 4540777, Int.negSucc 4034684, Int.ofNat 3759496, Int.negSucc 3162755, Int.ofNat 2582094, Int.negSucc 1937398, Int.ofNat 1035117, Int.negSucc 429494,
    Int.negSucc 705495, Int.ofNat 1164893, Int.negSucc 2306222, Int.ofNat 2552113, Int.negSucc 3365802, Int.ofNat 3438899, Int.negSucc 3608673, Int.ofNat 3656269,
    Int.negSucc 3074609, Int.ofNat 3197073, Int.negSucc 2090934, Int.ofNat 2088446, Int.negSucc 911239, Int.ofNat 249107, Int.ofNat 651223, Int.negSucc 2264499,
    Int.ofNat 2833993, Int.negSucc 4499622, Int.ofNat 4617958, Int.negSucc 4334848, Int.ofNat 3365044, Int.negSucc 346140, Int.negSucc 2002606, Int.ofNat 4951547,
    Int.negSucc 6696061, Int.ofNat 5690599, Int.negSucc 3725572, Int.ofNat 99384, Int.ofNat 4038763, Int.negSucc 4773742, Int.ofNat 4877497, Int.negSucc 2758657,
    Int.negSucc 795485, Int.ofNat 1245519, Int.negSucc 1735775, Int.ofNat 1347452, Int.negSucc 573946, Int.negSucc 77052, Int.ofNat 364754, Int.negSucc 341249,
    Int.ofNat 188716, Int.negSucc 53061, Int.negSucc 15002, Int.ofNat 29905, Int.negSucc 22039, Int.ofNat 11327, Int.negSucc 4501, Int.ofNat 1417,
    Int.negSucc 351, Int.ofNat 66, Int.negSucc 10, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3066143, Int.ofNat 5859239, Int.negSucc 6046530, Int.ofNat 5660529, Int.negSucc 5765977, Int.ofNat 5224533, Int.negSucc 5226619, Int.ofNat 4487427,
    Int.negSucc 4343200, Int.ofNat 3388883, Int.negSucc 3046551, Int.ofNat 1916745, Int.negSucc 1339736, Int.ofNat 159486, Int.ofNat 638282, Int.negSucc 1657585,
    Int.ofNat 2573961, Int.negSucc 3191567, Int.ofNat 4017291, Int.negSucc 4089443, Int.ofNat 4538991, Int.negSucc 4163196, Int.ofNat 3977747, Int.negSucc 3515513,
    Int.ofNat 2618966, Int.negSucc 2444100, Int.ofNat 1064604, Int.negSucc 1097920, Int.negSucc 272574, Int.ofNat 747311, Int.negSucc 1598001, Int.ofNat 3178904,
    Int.negSucc 3244029, Int.ofNat 4990640, Int.negSucc 4234902, Int.ofNat 3647070, Int.negSucc 2099810, Int.negSucc 1676568, Int.ofNat 3505174, Int.negSucc 6492182,
    Int.ofNat 6825127, Int.negSucc 4367402, Int.ofNat 1631334, Int.ofNat 2780463, Int.negSucc 5974215, Int.ofNat 4777669, Int.negSucc 3518526, Int.ofNat 213704,
    Int.ofNat 3087049, Int.negSucc 1557452, Int.ofNat 1011030, Int.negSucc 308551, Int.negSucc 192694, Int.ofNat 368608, Int.negSucc 303520, Int.ofNat 155156,
    Int.negSucc 36254, Int.negSucc 19802, Int.ofNat 29879, Int.negSucc 21181, Int.ofNat 10808, Int.negSucc 4320, Int.ofNat 1382, Int.negSucc 353,
    Int.ofNat 72, Int.negSucc 12, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_ccc5_p9 : List (List Int) := [
  [
    Int.ofNat 1246480, Int.negSucc 2433181, Int.ofNat 2438132, Int.negSucc 2301592, Int.ofNat 2265328, Int.negSucc 2024883, Int.ofNat 1952850, Int.negSucc 1583798,
    Int.ofNat 1475862, Int.negSucc 969070, Int.ofNat 824127, Int.negSucc 203396, Int.ofNat 25519, Int.ofNat 636895, Int.negSucc 831911, Int.ofNat 1414244,
    Int.negSucc 1593882, Int.ofNat 1954256, Int.negSucc 2068207, Int.ofNat 2111099, Int.negSucc 2096496, Int.ofNat 1852124, Int.negSucc 1648198, Int.ofNat 1297242,
    Int.negSucc 874488, Int.ofNat 640336, Int.negSucc 46563, Int.negSucc 28278, Int.ofNat 623270, Int.negSucc 798200, Int.ofNat 1115860, Int.negSucc 1658823,
    Int.ofNat 1447175, Int.negSucc 2014140, Int.ofNat 1276115, Int.negSucc 873417, Int.ofNat 8579, Int.ofNat 1612948, Int.negSucc 1947051, Int.ofNat 2943572,
    Int.negSucc 2284431, Int.ofNat 797780, Int.ofNat 482396, Int.negSucc 2323613, Int.ofNat 2841399, Int.negSucc 1595529, Int.ofNat 542836, Int.ofNat 1104125,
    Int.negSucc 2023165, Int.ofNat 666694, Int.negSucc 81415, Int.negSucc 270510, Int.ofNat 350834, Int.negSucc 257547, Int.ofNat 119957, Int.negSucc 20016,
    Int.negSucc 23647, Int.ofNat 29068, Int.negSucc 19820, Int.ofNat 10022, Int.negSucc 4022, Int.ofNat 1306, Int.negSucc 343, Int.ofNat 74,
    Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 567767, Int.negSucc 1031767, Int.ofNat 1131809, Int.negSucc 1027359, Int.ofNat 1115492, Int.negSucc 1010198, Int.ofNat 1071787, Int.negSucc 964721,
    Int.ofNat 978735, Int.negSucc 871240, Int.ofNat 813153, Int.negSucc 712146, Int.ofNat 561385, Int.negSucc 481374, Int.ofNat 233852, Int.negSucc 194390,
    Int.negSucc 122964, Int.ofNat 108184, Int.negSucc 429821, Int.ofNat 371939, Int.negSucc 606068, Int.ofNat 556298, Int.negSucc 624763, Int.ofNat 659809,
    Int.negSucc 550514, Int.ofNat 705595, Int.negSucc 492299, Int.ofNat 668929, Int.negSucc 453119, Int.ofNat 414658, Int.negSucc 218832, Int.negSucc 201150,
    Int.ofNat 443978, Int.negSucc 1013672, Int.ofNat 1258480, Int.negSucc 1349770, Int.ofNat 1252092, Int.negSucc 527879, Int.negSucc 194357, Int.ofNat 1051340,
    Int.negSucc 1814118, Int.ofNat 1721084, Int.negSucc 1340056, Int.ofNat 481974, Int.ofNat 818704, Int.negSucc 1130873, Int.ofNat 1382042, Int.negSucc 1009582,
    Int.ofNat 47103, Int.ofNat 91372, Int.negSucc 308115, Int.ofNat 314606, Int.negSucc 207224, Int.ofNat 85796, Int.negSucc 5605, Int.negSucc 26190,
    Int.ofNat 27501, Int.negSucc 18052, Int.ofNat 9033, Int.negSucc 3635, Int.ofNat 1195, Int.negSucc 322, Int.ofNat 73, Int.negSucc 16,
    Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1220361, Int.ofNat 2318297, Int.negSucc 2406685, Int.ofNat 2240366, Int.negSucc 2295334, Int.ofNat 2069551, Int.negSucc 2081371, Int.ofNat 1781397,
    Int.negSucc 1731473, Int.ofNat 1353629, Int.negSucc 1219580, Int.ofNat 784007, Int.negSucc 549574, Int.ofNat 110594, Int.ofNat 219770, Int.negSucc 575957,
    Int.ofNat 961586, Int.negSucc 1144341, Int.ofNat 1500874, Int.negSucc 1470742, Int.ofNat 1683233, Int.negSucc 1510234, Int.ofNat 1474988, Int.negSucc 1336039,
    Int.ofNat 1021291, Int.negSucc 1071745, Int.ofNat 560166, Int.negSucc 716949, Int.ofNat 182084, Int.negSucc 53729, Int.negSucc 334197, Int.ofNat 1071312,
    Int.negSucc 1220761, Int.ofNat 2140962, Int.negSucc 1984565, Int.ofNat 1886982, Int.negSucc 1306915, Int.negSucc 312523, Int.ofNat 1209181, Int.negSucc 2649652,
    Int.ofNat 3038692, Int.negSucc 2159599, Int.ofNat 1111724, Int.ofNat 741042, Int.negSucc 2280742, Int.ofNat 1901653, Int.negSucc 1631387, Int.ofNat 410335,
    Int.ofNat 978086, Int.negSucc 308946, Int.ofNat 265363, Int.negSucc 156699, Int.ofNat 54965, Int.ofNat 6070, Int.negSucc 27264, Int.ofNat 25277,
    Int.negSucc 15998, Int.ofNat 7916, Int.negSucc 3190, Int.ofNat 1061, Int.negSucc 293, Int.ofNat 70, Int.negSucc 16, Int.ofNat 5,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 918401, Int.negSucc 1776278, Int.ofNat 1806752, Int.negSucc 1705091, Int.ofNat 1710124, Int.negSucc 1552140, Int.ofNat 1529458, Int.negSucc 1300894,
    Int.ofNat 1242707, Int.negSucc 938455, Int.ofNat 834883, Int.negSucc 469581, Int.ofNat 314491, Int.ofNat 68442, Int.negSucc 269531, Int.ofNat 598537,
    Int.negSucc 820459, Int.ofNat 1016185, Int.negSucc 1210244, Int.ofNat 1228727, Int.negSucc 1328633, Int.ofNat 1208987, Int.negSucc 1151091, Int.ofNat 1020156,
    Int.negSucc 776324, Int.ofNat 759432, Int.negSucc 369430, Int.ofNat 429714, Int.negSucc 8930, Int.negSucc 115238, Int.ofNat 412348, Int.negSucc 945989,
    Int.ofNat 992139, Int.negSucc 1627463, Int.ofNat 1368856, Int.negSucc 1239458, Int.ofNat 719762, Int.ofNat 509731, Int.negSucc 1050490, Int.ofNat 2066725,
    Int.negSucc 2100665, Int.ofNat 1328791, Int.negSucc 507861, Int.negSucc 880606, Int.ofNat 1767087, Int.negSucc 1297780, Int.ofNat 957673, Int.ofNat 19659,
    Int.negSucc 897479, Int.ofNat 209645, Int.negSucc 109743, Int.ofNat 29117, Int.ofNat 14535, Int.negSucc 26894, Int.ofNat 22550, Int.negSucc 13790,
    Int.ofNat 6745, Int.negSucc 2720, Int.ofNat 915, Int.negSucc 259, Int.ofNat 64, Int.negSucc 16, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 344714, Int.ofNat 687977, Int.negSucc 676941, Int.ofNat 657069, Int.negSucc 637300, Int.ofNat 591553, Int.negSucc 564726, Int.ofNat 485900,
    Int.negSucc 452228, Int.ofNat 336497, Int.negSucc 295750, Int.ofNat 146931, Int.negSucc 99706, Int.negSucc 66761, Int.ofNat 117698, Int.negSucc 274003,
    Int.ofNat 322573, Int.negSucc 434860, Int.ofNat 470907, Int.negSucc 514388, Int.ofNat 523570, Int.negSucc 500966, Int.ofNat 466325, Int.negSucc 413813,
    Int.ofNat 321636, Int.negSucc 283833, Int.ofNat 136530, Int.negSucc 114389, Int.negSucc 52944, Int.ofNat 128229, Int.negSucc 243757, Int.ofNat 433314,
    Int.negSucc 418600, Int.ofNat 615501, Int.negSucc 448305, Int.ofNat 367287, Int.negSucc 131932, Int.negSucc 319644, Int.ofNat 451912, Int.negSucc 789840,
    Int.ofNat 672185, Int.negSucc 348689, Int.ofNat 34238, Int.ofNat 467622, Int.negSucc 652987, Int.ofNat 414372, Int.negSucc 227172, Int.negSucc 151949,
    Int.ofNat 386294, Int.negSucc 69243, Int.ofNat 9131, Int.ofNat 19741, Int.negSucc 25272, Int.ofNat 19514, Int.negSucc 11558, Int.ofNat 5588,
    Int.negSucc 2254, Int.ofNat 766, Int.negSucc 222, Int.ofNat 57, Int.negSucc 15, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 54911, Int.ofNat 86439, Int.negSucc 108546, Int.ofNat 84656, Int.negSucc 104121, Int.ofNat 80286, Int.negSucc 94897, Int.ofNat 71952,
    Int.negSucc 78649, Int.ofNat 58268, Int.negSucc 53596, Int.ofNat 38789, Int.negSucc 20042, Int.ofNat 15195, Int.ofNat 17728, Int.negSucc 7979,
    Int.ofNat 50572, Int.negSucc 24299, Int.ofNat 66696, Int.negSucc 29121, Int.ofNat 58521, Int.negSucc 25089, Int.ofNat 32051, Int.negSucc 24512,
    Int.ofNat 10226, Int.negSucc 41285, Int.ofNat 18614, Int.negSucc 71288, Int.ofNat 53516, Int.negSucc 78361, Int.ofNat 62287, Int.negSucc 16949,
    Int.negSucc 15748, Int.ofNat 103003, Int.negSucc 149202, Int.ofNat 175703, Int.negSucc 177493, Int.ofNat 83340, Int.ofNat 14948, Int.negSucc 127428,
    Int.ofNat 245753, Int.negSucc 221547, Int.ofNat 174369, Int.negSucc 62663, Int.negSucc 126784, Int.ofNat 140093, Int.negSucc 174887, Int.ofNat 121753,
    Int.ofNat 16879, Int.negSucc 4877, Int.ofNat 22008, Int.negSucc 22703, Int.ofNat 16371, Int.negSucc 9416, Int.ofNat 4500, Int.negSucc 1815,
    Int.ofNat 623, Int.negSucc 185, Int.ofNat 49, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 197564, Int.negSucc 372358, Int.ofNat 388573, Int.negSucc 357472, Int.ofNat 367423, Int.negSucc 325392, Int.ofNat 327692, Int.negSucc 272525,
    Int.ofNat 264360, Int.negSucc 196122, Int.ofNat 174117, Int.negSucc 97423, Int.ofNat 59267, Int.ofNat 15008, Int.negSucc 68231, Int.ofNat 123785,
    Int.negSucc 185194, Int.ofNat 205932, Int.negSucc 261825, Int.ofNat 242669, Int.negSucc 274788, Int.ofNat 232497, Int.negSucc 224714, Int.ofNat 196409,
    Int.negSucc 144116, Int.ofNat 161245, Int.negSucc 77677, Int.ofNat 123163, Int.negSucc 35471, Int.ofNat 29729, Int.ofNat 35484, Int.negSucc 161954,
    Int.ofNat 189511, Int.negSucc 363477, Int.ofNat 340001, Int.negSucc 335866, Int.ofNat 238741, Int.ofNat 46265, Int.negSucc 200231, Int.ofNat 459555,
    Int.negSucc 529150, Int.ofNat 371957, Int.negSucc 194931, Int.negSucc 128007, Int.ofNat 394704, Int.negSucc 307934, Int.ofNat 269517, Int.negSucc 60570,
    Int.negSucc 172499, Int.ofNat 21900, Int.negSucc 19549, Int.ofNat 13311, Int.negSucc 7453, Int.ofNat 3523, Int.negSucc 1421, Int.ofNat 493,
    Int.negSucc 149, Int.ofNat 42, Int.negSucc 12, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 182067, Int.ofNat 350320, Int.negSucc 357942, Int.ofNat 335819, Int.negSucc 338071, Int.ofNat 304753, Int.negSucc 301059, Int.ofNat 253942,
    Int.negSucc 242589, Int.ofNat 181056, Int.negSucc 159903, Int.ofNat 87463, Int.negSucc 55168, Int.negSucc 18811, Int.ofNat 61104, Int.negSucc 121800,
    Int.ofNat 168759, Int.negSucc 200496, Int.ofNat 241822, Int.negSucc 237400, Int.ofNat 259221, Int.negSucc 229790, Int.ofNat 219134, Int.negSucc 194189,
    Int.ofNat 145885, Int.negSucc 152517, Int.ofNat 75299, Int.negSucc 102201, Int.ofNat 18871, Int.negSucc 3051, Int.negSucc 58058, Int.ofNat 171896,
    Int.negSucc 188496, Int.ofNat 335762, Int.negSucc 295132, Int.ofNat 282318, Int.negSucc 182303, Int.negSucc 75003, Int.ofNat 196927, Int.negSucc 423402,
    Int.ofNat 452102, Int.negSucc 302849, Int.ofNat 140047, Int.ofNat 149494, Int.negSucc 353206, Int.ofNat 262213, Int.negSucc 212920, Int.ofNat 20691,
    Int.ofNat 165549, Int.negSucc 16165, Int.ofNat 10487, Int.negSucc 5731, Int.ofNat 2682, Int.negSucc 1082, Int.ofNat 379, Int.negSucc 117,
    Int.ofNat 34, Int.negSucc 10, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

def st_HH_ccc5_M : List (List Int) := st_HH_ccc5_p0 ++ st_HH_ccc5_p1 ++ st_HH_ccc5_p2 ++ st_HH_ccc5_p3 ++ st_HH_ccc5_p4 ++ st_HH_ccc5_p5 ++ st_HH_ccc5_p6 ++ st_HH_ccc5_p7 ++ st_HH_ccc5_p8 ++ st_HH_ccc5_p9
def st_HH_ccc5 : List (List Int) × Nat := (st_HH_ccc5_M, 201146515684805550)
private theorem cert_HH_ccc5_s0 :
    bsCheckConv80Slice (bsPrepC2 false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 0 (st_HH_ccc5).1 199338073748873493 = true := by decide +kernel
private theorem cert_HH_ccc5_s1 :
    bsCheckConv80Slice (bsPrepC2 false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 16 (st_HH_ccc5).1 633108661996641 = true := by decide +kernel
private theorem cert_HH_ccc5_s2 :
    bsCheckConv80Slice (bsPrepC2 false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 32 (st_HH_ccc5).1 1266359935495 = true := by decide +kernel
private theorem cert_HH_ccc5_s3 :
    bsCheckConv80Slice (bsPrepC2 false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 48 (st_HH_ccc5).1 522187804531 = true := by decide +kernel
private theorem cert_HH_ccc5_s4 :
    bsCheckConv80Slice (bsPrepC2 false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 64 (st_HH_ccc5).1 146689756553 = true := by decide +kernel
private theorem cert_HH_ccc5_sj :
    bsCheckConv80Join (bsPrepC2 false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) st_HH_ccc5 199338073748873493 633108661996641 1266359935495 522187804531 146689756553 = true := by decide +kernel

theorem cert_HH_ccc5 :
    bTube2DEq (fStageC2Chunk false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_HH_ccc5 = true :=
  cert_fStageC2Chunk_split5 false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs st_HH_ccc5
    199338073748873493 633108661996641 1266359935495 522187804531 146689756553 cert_HH_ccc5_s0 cert_HH_ccc5_s1 cert_HH_ccc5_s2 cert_HH_ccc5_s3 cert_HH_ccc5_s4 cert_HH_ccc5_sj

end TruthMines.UnconditionalPrimeGaps

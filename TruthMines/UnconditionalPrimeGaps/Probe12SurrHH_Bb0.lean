import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_HH_bxc4_p0 : List (List Int) := [
  [
    Int.ofNat 1577134587503, Int.negSucc 2468430275598, Int.ofNat 721744151027, Int.ofNat 1310266034432, Int.negSucc 2770989229968, Int.ofNat 3123755942507, Int.negSucc 2363111114718, Int.ofNat 947681080921,
    Int.ofNat 476891098868, Int.negSucc 1395320569688, Int.ofNat 1616673427149, Int.negSucc 1275233314253, Int.ofNat 682441616780, Int.negSucc 140064826469, Int.negSucc 183991829191, Int.ofNat 276614810741,
    Int.negSucc 221919450676, Int.ofNat 121955580336, Int.negSucc 43259241007, Int.ofNat 5009575359, Int.ofNat 3894752646, Int.negSucc 1545945265, Int.negSucc 856712746, Int.ofNat 791387482,
    Int.ofNat 120238636, Int.negSucc 413481123, Int.ofNat 85809944, Int.ofNat 214660959, Int.negSucc 168998658, Int.negSucc 44286767, Int.ofNat 144743291, Int.negSucc 70826360,
    Int.negSucc 44564215, Int.ofNat 77487924, Int.negSucc 27018999, Int.negSucc 29286868, Int.ofNat 37562085, Int.negSucc 8773005, Int.negSucc 17119288, Int.ofNat 17479188,
    Int.negSucc 2291755, Int.negSucc 8639504, Int.ofNat 7717295, Int.negSucc 388908, Int.negSucc 3823719, Int.ofNat 2745432, Int.ofNat 7608, Int.negSucc 1418600,
    Int.ofNat 641128, Int.ofNat 316268, Int.negSucc 370930, Int.negSucc 106892, Int.ofNat 692977, Int.ofNat 88853, Int.negSucc 691979, Int.ofNat 72365,
    Int.ofNat 43969, Int.negSucc 212890, Int.ofNat 355898, Int.ofNat 8567, Int.negSucc 211942, Int.ofNat 290857, Int.negSucc 33380, Int.negSucc 238822,
    Int.ofNat 135370, Int.negSucc 9133, Int.negSucc 86142, Int.ofNat 89476, Int.negSucc 16432, Int.negSucc 12895, Int.ofNat 23580, Int.negSucc 15870,
    Int.ofNat 5561, Int.negSucc 1867, Int.negSucc 197, Int.ofNat 85, Int.negSucc 58, Int.negSucc 22, Int.ofNat 25, Int.negSucc 14
],
  [
    Int.ofNat 6593351195003, Int.negSucc 11625069210979, Int.ofNat 7538786674311, Int.negSucc 2448746549638, Int.negSucc 1884193010852, Int.ofNat 4202248776977, Int.negSucc 4197292582710, Int.ofNat 2482781706843,
    Int.negSucc 168480861379, Int.negSucc 1699541149792, Int.ofNat 2548552497317, Int.negSucc 2381525778083, Int.ofNat 1599674521239, Int.negSucc 703086387013, Int.ofNat 45312335366, Int.ofNat 259889205626,
    Int.negSucc 288009284021, Int.ofNat 187135009676, Int.negSucc 78290887818, Int.ofNat 14944272740, Int.ofNat 4488261419, Int.negSucc 3009361054, Int.negSucc 946785835, Int.ofNat 1374488925,
    Int.ofNat 7586558, Int.negSucc 657125514, Int.ofNat 209847002, Int.ofNat 337567405, Int.negSucc 322082577, Int.negSucc 46805247, Int.ofNat 262787507, Int.negSucc 153462190,
    Int.negSucc 67352863, Int.ofNat 149682436, Int.negSucc 62330020, Int.negSucc 52880226, Int.ofNat 77797966, Int.negSucc 21414736, Int.negSucc 35656295, Int.ofNat 39747578,
    Int.negSucc 6954902, Int.negSucc 19542613, Int.ofNat 19217202, Int.negSucc 2352763, Int.negSucc 8682594, Int.ofNat 7283034, Int.negSucc 938946, Int.negSucc 2879999,
    Int.ofNat 1546462, Int.ofNat 383089, Int.negSucc 177188, Int.negSucc 823938, Int.ofNat 1391514, Int.ofNat 857777, Int.negSucc 2222947, Int.ofNat 411463,
    Int.ofNat 754046, Int.negSucc 1427796, Int.ofNat 950029, Int.ofNat 796490, Int.negSucc 1265058, Int.ofNat 572559, Int.ofNat 604760, Int.negSucc 982568,
    Int.ofNat 181004, Int.ofNat 402037, Int.negSucc 463269, Int.ofNat 163650, Int.ofNat 163897, Int.negSucc 211472, Int.ofNat 128045, Int.negSucc 20685,
    Int.negSucc 39718, Int.ofNat 46636, Int.negSucc 34678, Int.ofNat 18786, Int.negSucc 8633, Int.ofNat 3331, Int.negSucc 1127, Int.ofNat 337
],
  [
    Int.ofNat 9758915710780, Int.negSucc 17570094953889, Int.ofNat 12427190701821, Int.negSucc 5879491344089, Int.ofNat 33004248630, Int.ofNat 3545110558398, Int.negSucc 4360794699211, Int.ofNat 2998773320421,
    Int.negSucc 671794618331, Int.negSucc 1404784862134, Int.ofNat 2495502156229, Int.negSucc 2497953407175, Int.ofNat 1779992478773, Int.negSucc 863393345644, Int.ofNat 146627415246, Int.ofNat 216799628690,
    Int.negSucc 282008434451, Int.ofNat 195552373783, Int.negSucc 87007854351, Int.ofNat 19333700490, Int.ofNat 3520624013, Int.negSucc 3275087994, Int.negSucc 734765598, Int.ofNat 1424641145,
    Int.negSucc 88763339, Int.negSucc 647956879, Int.ofNat 252781499, Int.ofNat 315715793, Int.negSucc 336727640, Int.negSucc 26293719, Int.ofNat 260635427, Int.negSucc 165372184,
    Int.negSucc 58168587, Int.ofNat 150725684, Int.negSucc 68375273, Int.negSucc 49553658, Int.ofNat 78970807, Int.negSucc 23718145, Int.negSucc 35153343, Int.ofNat 40825665,
    Int.negSucc 7761264, Int.negSucc 19953142, Int.ofNat 20138059, Int.negSucc 2711824, Int.negSucc 9076434, Int.ofNat 7898253, Int.negSucc 1228788, Int.negSucc 3045869,
    Int.ofNat 1851961, Int.ofNat 197722, Int.negSucc 97789, Int.negSucc 776146, Int.ofNat 1227299, Int.ofNat 1021795, Int.negSucc 2322976, Int.ofNat 358975,
    Int.ofNat 994320, Int.negSucc 1657505, Int.ofNat 903132, Int.ofNat 1109738, Int.negSucc 1493466, Int.ofNat 463987, Int.ofNat 888827, Int.negSucc 1126061,
    Int.ofNat 77926, Int.ofNat 596806, Int.negSucc 558486, Int.ofNat 116497, Int.ofNat 275579, Int.negSucc 299061, Int.ofNat 156836, Int.negSucc 5173,
    Int.negSucc 71356, Int.ofNat 74973, Int.negSucc 53169, Int.ofNat 28610, Int.negSucc 13064, Int.ofNat 5073, Int.negSucc 1731, Int.ofNat 524
],
  [
    Int.ofNat 1457979245495, Int.negSucc 2008474984086, Int.negSucc 288178173071, Int.ofNat 2912301757470, Int.negSucc 4694151082882, Int.ofNat 4909515594703, Int.negSucc 3573449291936, Int.ofNat 1348990218433,
    Int.ofNat 838531314078, Int.negSucc 2248631569692, Int.ofNat 2604619342432, Int.negSucc 2101413118197, Int.ofNat 1198310624081, Int.negSucc 349419186847, Int.negSucc 182159214723, Int.ofNat 362822945216,
    Int.negSucc 309767795834, Int.ofNat 174916148881, Int.negSucc 62386102566, Int.ofNat 6307716951, Int.ofNat 6604967017, Int.negSucc 2541588898, Int.negSucc 1451616124, Int.ofNat 1370742386,
    Int.ofNat 180378135, Int.negSucc 723309742, Int.ofNat 173052570, Int.ofNat 378403351, Int.negSucc 327999962, Int.negSucc 55672198, Int.ofNat 266174263, Int.negSucc 152980381,
    Int.negSucc 64972612, Int.ofNat 147031608, Int.negSucc 64949021, Int.negSucc 46435186, Int.ofNat 74426913, Int.negSucc 24869230, Int.negSucc 29267131, Int.ofNat 36613186,
    Int.negSucc 8889011, Int.negSucc 15479444, Int.ofNat 17022985, Int.negSucc 2994813, Int.negSucc 7105742, Int.ofNat 6342841, Int.negSucc 841429, Int.negSucc 2724710,
    Int.ofNat 1587581, Int.ofNat 515342, Int.negSucc 828408, Int.negSucc 197533, Int.ofNat 1572598, Int.negSucc 906, Int.negSucc 1517733, Int.ofNat 414637,
    Int.negSucc 20578, Int.negSucc 530373, Int.ofNat 942360, Int.negSucc 100951, Int.negSucc 528041, Int.ofNat 762969, Int.negSucc 145427, Int.negSucc 557345,
    Int.ofNat 391858, Int.negSucc 60854, Int.negSucc 210120, Int.ofNat 242602, Int.negSucc 71448, Int.negSucc 22905, Int.ofNat 62219, Int.negSucc 48507,
    Int.ofNat 21779, Int.negSucc 8371, Int.ofNat 915, Int.ofNat 157, Int.negSucc 337, Int.ofNat 121, Int.negSucc 29, Int.ofNat 2
],
  [
    Int.ofNat 4780944087647, Int.negSucc 8082485165202, Int.ofNat 4241428170189, Int.ofNat 449518033738, Int.negSucc 4256527325358, Int.ofNat 5973464908378, Int.negSucc 5363991253334, Int.ofNat 3117064865197,
    Int.negSucc 400221404754, Int.negSucc 1716541727176, Int.ofNat 2673663441629, Int.negSucc 2514180085431, Int.ofNat 1688521236792, Int.negSucc 738363803505, Int.ofNat 41766972119, Int.ofNat 280576791072,
    Int.negSucc 308995345846, Int.ofNat 200573478911, Int.negSucc 83770640913, Int.ofNat 15592426535, Int.ofNat 5400457781, Int.negSucc 3676463941, Int.negSucc 875296621, Int.ofNat 1557653623,
    Int.negSucc 94276375, Int.negSucc 702834525, Int.ofNat 292450869, Int.ofNat 317616444, Int.negSucc 365249973, Int.negSucc 1089366, Int.ofNat 257943894, Int.negSucc 181521678,
    Int.negSucc 41635047, Int.ofNat 148431247, Int.negSucc 79001129, Int.negSucc 38473018, Int.ofNat 77097251, Int.negSucc 30294005, Int.negSucc 28076451, Int.ofNat 39219003,
    Int.negSucc 10919349, Int.negSucc 16260087, Int.ofNat 19056328, Int.negSucc 3910374, Int.negSucc 7790046, Int.ofNat 7539559, Int.negSucc 1444129, Int.negSucc 2943903,
    Int.ofNat 2053642, Int.ofNat 192137, Int.negSucc 586503, Int.negSucc 221398, Int.ofNat 1308767, Int.ofNat 351955, Int.negSucc 1805364, Int.ofNat 361053,
    Int.ofNat 482132, Int.negSucc 1016244, Int.ofNat 851668, Int.ofNat 510512, Int.negSucc 955778, Int.ofNat 546999, Int.ofNat 377707, Int.negSucc 806085,
    Int.ofNat 196611, Int.ofNat 285825, Int.negSucc 370613, Int.ofNat 154566, Int.ofNat 121992, Int.negSucc 169785, Int.ofNat 107245, Int.negSucc 19896,
    Int.negSucc 31984, Int.ofNat 38555, Int.negSucc 29126, Int.ofNat 15855, Int.negSucc 7302, Int.ofNat 2814, Int.negSucc 947, Int.ofNat 281
],
  [
    Int.ofNat 9116330384981, Int.negSucc 16625116500662, Int.ofNat 12320474064708, Int.negSucc 6665389024042, Int.ofNat 1307773532405, Int.ofNat 2414191569138, Int.negSucc 3904418896003, Int.ofNat 3399474923810,
    Int.negSucc 1722252049507, Int.negSucc 146958101138, Int.ofNat 1469004755843, Int.negSucc 1951560016372, Int.ofNat 1718968441560, Int.negSucc 1120622942633, Int.ofNat 508250164923, Int.negSucc 91171548705,
    Int.negSucc 91274335388, Int.ofNat 110350961413, Int.negSucc 63989705846, Int.ofNat 19425110750, Int.ofNat 812579417, Int.negSucc 2988743857, Int.ofNat 5882379, Int.ofNat 1160544308,
    Int.negSucc 316900912, Int.negSucc 469987543, Int.ofNat 314770384, Int.ofNat 199611726, Int.negSucc 337097273, Int.ofNat 57634603, Int.ofNat 213039420, Int.negSucc 196187569,
    Int.negSucc 3828539, Int.ofNat 134481589, Int.negSucc 93152436, Int.negSucc 22276752, Int.ofNat 76267551, Int.negSucc 38988489, Int.negSucc 23488620, Int.ofNat 42686795,
    Int.negSucc 16074294, Int.negSucc 15633928, Int.ofNat 22421753, Int.negSucc 6780314, Int.negSucc 7850362, Int.ofNat 9344545, Int.negSucc 2806458, Int.negSucc 2885935,
    Int.ofNat 2562605, Int.negSucc 117339, Int.negSucc 342928, Int.negSucc 497999, Int.ofNat 1407985, Int.ofNat 595240, Int.negSucc 2371357, Int.ofNat 727312,
    Int.ofNat 790588, Int.negSucc 1707759, Int.ofNat 1185835, Int.ofNat 904355, Int.negSucc 1578085, Int.ofNat 687652, Int.ofNat 753044, Int.negSucc 1204431,
    Int.ofNat 235863, Int.ofNat 534341, Int.negSucc 599105, Int.ofNat 195500, Int.ofNat 227179, Int.negSucc 297763, Int.ofNat 177155, Int.negSucc 26250,
    Int.negSucc 59361, Int.ofNat 70991, Int.negSucc 52966, Int.ofNat 29504, Int.negSucc 13792, Int.ofNat 5475, Int.negSucc 1902, Int.ofNat 585
],
  [
    Int.ofNat 1725091976151, Int.negSucc 2854747957849, Int.ofNat 1306130724359, Int.ofNat 588961436762, Int.negSucc 2121675776057, Int.ofNat 2779266528941, Int.negSucc 2436003064256, Int.ofNat 1358402142860,
    Int.negSucc 41826905033, Int.negSucc 1026013086739, Int.ofNat 1556751870163, Int.negSucc 1529656918231, Int.ofNat 1130584618549, Int.negSucc 618735911320, Int.ofNat 200238779320, Int.ofNat 35377480656,
    Int.negSucc 105851458301, Int.ofNat 82947249506, Int.negSucc 36773514376, Int.ofNat 5698867147, Int.ofNat 4014346667, Int.negSucc 2244786744, Int.negSucc 766241402, Int.ofNat 1172928238,
    Int.negSucc 78689287, Int.negSucc 563197152, Int.ofNat 270048066, Int.ofNat 247893863, Int.negSucc 341875265, Int.ofNat 49041779, Int.ofNat 211624636, Int.negSucc 192842185,
    Int.ofNat 1604677, Int.ofNat 126869576, Int.negSucc 94769026, Int.negSucc 12391572, Int.ofNat 69328990, Int.negSucc 42281245, Int.negSucc 14501276, Int.ofNat 37301538,
    Int.negSucc 17913998, Int.negSucc 10206970, Int.ofNat 19101592, Int.negSucc 7340276, Int.negSucc 5800150, Int.ofNat 8091194, Int.negSucc 2707294, Int.negSucc 2688430,
    Int.ofNat 2694790, Int.negSucc 82642, Int.negSucc 1074854, Int.ofNat 375890, Int.ofNat 1430761, Int.negSucc 378072, Int.negSucc 1442015, Int.ofNat 604487,
    Int.negSucc 15444, Int.negSucc 650625, Int.ofNat 1034382, Int.ofNat 6313, Int.negSucc 717103, Int.ofNat 761170, Int.ofNat 6704, Int.negSucc 697799,
    Int.ofNat 372957, Int.ofNat 85899, Int.negSucc 309962, Int.ofNat 228861, Int.ofNat 18658, Int.negSucc 113819, Int.ofNat 102584, Int.negSucc 42202,
    Int.negSucc 7397, Int.ofNat 21961, Int.negSucc 20505, Int.ofNat 12314, Int.negSucc 6082, Int.ofNat 2480, Int.negSucc 875, Int.ofNat 272
],
  [
    Int.negSucc 467983244198, Int.ofNat 1419104068196, Int.negSucc 2651370183888, Int.ofNat 4079071342149, Int.negSucc 5058329470815, Int.ofNat 5133182091812, Int.negSucc 4217288039130, Int.ofNat 2602916963768,
    Int.negSucc 807314566850, Int.negSucc 657933449251, Int.ofNat 1481947907299, Int.negSucc 1632708387049, Int.ofNat 1304382476784, Int.negSucc 784043022476, Int.ofNat 315884099193, Int.negSucc 24273831035,
    Int.negSucc 87050813644, Int.ofNat 84116172224, Int.negSucc 42292764323, Int.ofNat 8686439497, Int.ofNat 3968257066, Int.negSucc 3196379376, Int.negSucc 238177252, Int.ofNat 1247523414,
    Int.negSucc 312543946, Int.negSucc 497691308, Int.ofNat 358979392, Int.ofNat 167830740, Int.negSucc 353401733, Int.ofNat 108407347, Int.ofNat 179854572, Int.negSucc 209862364,
    Int.ofNat 34344334, Int.ofNat 114412119, Int.negSucc 106691496, Int.ofNat 4013596, Int.ofNat 64916218, Int.negSucc 49299335, Int.negSucc 6725019, Int.ofNat 35962703,
    Int.negSucc 21478244, Int.negSucc 6863396, Int.ofNat 18770407, Int.negSucc 8945436, Int.negSucc 4629577, Int.ofNat 8102261, Int.negSucc 3234597, Int.negSucc 2426968,
    Int.ofNat 2830496, Int.negSucc 184657, Int.negSucc 1220928, Int.ofNat 610298, Int.ofNat 1477726, Int.negSucc 726338, Int.negSucc 1272927, Int.ofNat 714307,
    Int.negSucc 238871, Int.negSucc 428919, Int.ofNat 1069700, Int.negSucc 271352, Int.negSucc 515056, Int.ofNat 837411, Int.negSucc 241747, Int.negSucc 572655,
    Int.ofNat 462615, Int.negSucc 69579, Int.negSucc 234758, Int.ofNat 269434, Int.negSucc 70388, Int.negSucc 49090, Int.ofNat 83593, Int.negSucc 56265,
    Int.ofNat 17093, Int.ofNat 1187, Int.negSucc 7348, Int.ofNat 5544, Int.negSucc 3086, Int.ofNat 1326, Int.negSucc 479, Int.ofNat 150
]
]

private def st_HH_bxc4_p1 : List (List Int) := [
  [
    Int.ofNat 5479673469555, Int.negSucc 10006945623264, Int.ofNat 7397670283899, Int.negSucc 3806127113787, Int.ofNat 141103245159, Int.ofNat 2722369339429, Int.negSucc 4205956742484, Int.ofNat 4191999133208,
    Int.negSucc 3020888532574, Int.ofNat 1320800649224, Int.ofNat 254459885559, Int.negSucc 1261221948013, Int.ofNat 1576513537765, Int.negSucc 1355287804513, Int.ofNat 884679379146, Int.negSucc 426254029675,
    Int.ofNat 121948734616, Int.ofNat 12798389800, Int.negSucc 36522326055, Int.ofNat 18607866471, Int.negSucc 1644934178, Int.negSucc 3086604845, Int.ofNat 1036075576, Int.ofNat 889984091,
    Int.negSucc 681925229, Int.negSucc 229704134, Int.ofNat 439005089, Int.ofNat 148720, Int.negSucc 328277492, Int.ofNat 198005145, Int.ofNat 115622513, Int.negSucc 229165401,
    Int.ofNat 87278482, Int.ofNat 91463888, Int.negSucc 122858375, Int.ofNat 27250476, Int.ofNat 59400083, Int.negSucc 58031375, Int.ofNat 555848, Int.ofNat 37227626,
    Int.negSucc 26164709, Int.negSucc 5665651, Int.ofNat 21489785, Int.negSucc 11552407, Int.negSucc 4721181, Int.ofNat 10028411, Int.negSucc 4742650, Int.negSucc 2444319,
    Int.ofNat 3606225, Int.negSucc 802050, Int.negSucc 782965, Int.ofNat 526683, Int.ofNat 1117356, Int.negSucc 236499, Int.negSucc 1791164, Int.ofNat 814593,
    Int.ofNat 494262, Int.negSucc 1324137, Int.ofNat 1084034, Int.ofNat 679880, Int.negSucc 1313958, Int.ofNat 593500, Int.ofNat 600232, Int.negSucc 1046080,
    Int.ofNat 207814, Int.ofNat 492457, Int.negSucc 533787, Int.ofNat 160251, Int.ofNat 234948, Int.negSucc 298586, Int.ofNat 171533, Int.negSucc 18899,
    Int.negSucc 67854, Int.ofNat 78883, Int.negSucc 58502, Int.ofNat 32880, Int.negSucc 15459, Int.ofNat 6201, Int.negSucc 2173, Int.ofNat 674
],
  [
    Int.ofNat 1226072353837, Int.negSucc 2616936930316, Int.ofNat 2930414914929, Int.negSucc 2977941448942, Int.ofNat 2407436088792, Int.negSucc 1192195062719, Int.negSucc 314878701525, Int.ofNat 1566764228295,
    Int.negSucc 2121615789580, Int.ofNat 1866708693288, Int.negSucc 1042330765824, Int.ofNat 76838114079, Int.ofNat 645810761753, Int.negSucc 946999205865, Int.ofNat 873359238586, Int.negSucc 602062736899,
    Int.ofNat 314737368392, Int.negSucc 115782990592, Int.ofNat 21239794882, Int.ofNat 4233443406, Int.negSucc 2833425429, Int.negSucc 858823876, Int.ofNat 883820108, Int.ofNat 316455032,
    Int.negSucc 511063990, Int.negSucc 54889255, Int.ofNat 329405558, Int.negSucc 60753186, Int.negSucc 250747814, Int.ofNat 212819388, Int.ofNat 52184118, Int.negSucc 203896038,
    Int.ofNat 116554533, Int.ofNat 55884549, Int.negSucc 120313626, Int.ofNat 49878501, Int.ofNat 42649924, Int.negSucc 62339920, Int.ofNat 15115983, Int.ofNat 29611609,
    Int.negSucc 30036987, Int.ofNat 2154589, Int.ofNat 18118251, Int.negSucc 13648372, Int.negSucc 1570144, Int.ofNat 8865728, Int.negSucc 5353028, Int.negSucc 1716081,
    Int.ofNat 3623444, Int.negSucc 837311, Int.negSucc 1325565, Int.ofNat 1121055, Int.ofNat 1335636, Int.negSucc 1224829, Int.negSucc 1109905, Int.ofNat 1051743,
    Int.negSucc 417650, Int.negSucc 515730, Int.ofNat 1296099, Int.negSucc 332082, Int.negSucc 686948, Int.ofNat 959611, Int.negSucc 212458, Int.negSucc 707571,
    Int.ofNat 540420, Int.negSucc 4500, Int.negSucc 331640, Int.ofNat 309218, Int.negSucc 37823, Int.negSucc 113676, Int.ofNat 127967, Int.negSucc 67476,
    Int.ofNat 5105, Int.ofNat 20373, Int.negSucc 23198, Int.ofNat 15484, Int.negSucc 8138, Int.ofNat 3526, Int.negSucc 1310, Int.ofNat 427
],
  [
    Int.negSucc 6400942352882, Int.ofNat 11758005361635, Int.negSucc 9023854096198, Int.ofNat 5593975993805, Int.negSucc 2579836023526, Int.ofNat 716439797750, Int.negSucc 113510637866, Int.ofNat 347788271267,
    Int.negSucc 793015562893, Int.ofNat 970843911146, Int.negSucc 735562780826, Int.ofNat 237069225612, Int.ofNat 257900821210, Int.negSucc 548732872775, Int.ofNat 587384339207, Int.negSucc 452809966502,
    Int.ofNat 266497483401, Int.negSucc 117609254831, Int.ofNat 35587454128, Int.negSucc 5853718118, Int.ofNat 762849997, Int.negSucc 1086783521, Int.ofNat 469096379, Int.ofNat 457039138,
    Int.negSucc 466314304, Int.negSucc 98221071, Int.ofNat 349293179, Int.negSucc 83912653, Int.negSucc 239023202, Int.ofNat 233957396, Int.ofNat 15971036, Int.negSucc 189717477,
    Int.ofNat 134858198, Int.ofNat 30198069, Int.negSucc 114953418, Int.ofNat 65664863, Int.ofNat 26087399, Int.negSucc 61358862, Int.ofNat 26929967, Int.ofNat 19169031,
    Int.negSucc 29511902, Int.ofNat 8788059, Int.ofNat 12349399, Int.negSucc 13103437, Int.ofNat 1065406, Int.ofNat 6661739, Int.negSucc 4944075, Int.negSucc 1207604,
    Int.ofNat 3430179, Int.negSucc 901130, Int.negSucc 1712194, Int.ofNat 1985081, Int.ofNat 981450, Int.negSucc 1982447, Int.negSucc 108940, Int.ofNat 689051,
    Int.negSucc 899358, Int.ofNat 492421, Int.ofNat 786914, Int.negSucc 866735, Int.ofNat 218247, Int.ofNat 664649, Int.negSucc 717967, Int.negSucc 106633,
    Int.ofNat 435165, Int.negSucc 312483, Int.negSucc 3420, Int.ofNat 218659, Int.negSucc 151091, Int.ofNat 41444, Int.ofNat 34895, Int.negSucc 51131,
    Int.ofNat 31073, Int.negSucc 13501, Int.ofNat 2301, Int.ofNat 914, Int.negSucc 1230, Int.ofNat 722, Int.negSucc 313, Int.ofNat 113
],
  [
    Int.negSucc 2488098002485, Int.ofNat 4475641845723, Int.negSucc 3267651844128, Int.ofNat 2048348832032, Int.negSucc 1483063632244, Int.ofNat 1805451255311, Int.negSucc 2698458768188, Int.ofNat 3513466290570,
    Int.negSucc 3667376273401, Int.ofNat 2962428171167, Int.negSucc 1650304446001, Int.ofNat 240523586248, Int.ofNat 795267710659, Int.negSucc 1238727135650, Int.ofNat 1160627420464, Int.negSucc 803542825581,
    Int.ofNat 417235679455, Int.negSucc 148142149162, Int.ofNat 21614466580, Int.ofNat 9639182287, Int.negSucc 4392236102, Int.negSucc 2391806604, Int.ofNat 2370387900, Int.ofNat 166970584,
    Int.negSucc 1072143696, Int.ofNat 274665587, Int.ofNat 470866248, Int.negSucc 333736285, Int.negSucc 174746218, Int.ofNat 340536754, Int.negSucc 86743993, Int.negSucc 186649081,
    Int.ofNat 193006560, Int.negSucc 11478564, Int.negSucc 118764051, Int.ofNat 90629625, Int.ofNat 11409315, Int.negSucc 64013485, Int.ofNat 35356672, Int.ofNat 15788534,
    Int.negSucc 31513606, Int.ofNat 10989406, Int.ofNat 12620871, Int.negSucc 14648503, Int.ofNat 1798468, Int.ofNat 7295616, Int.negSucc 6047873, Int.negSucc 657327,
    Int.ofNat 3545567, Int.negSucc 1373195, Int.negSucc 981067, Int.ofNat 1611914, Int.ofNat 632731, Int.negSucc 1441393, Int.negSucc 637780, Int.ofNat 863133,
    Int.negSucc 264148, Int.negSucc 349019, Int.ofNat 879953, Int.negSucc 98486, Int.negSucc 501971, Int.ofNat 539794, Int.negSucc 65535, Int.negSucc 522955,
    Int.ofNat 301472, Int.ofNat 99212, Int.negSucc 259551, Int.ofNat 184021, Int.ofNat 40695, Int.negSucc 133046, Int.ofNat 107932, Int.negSucc 38991,
    Int.negSucc 17101, Int.ofNat 33852, Int.negSucc 29797, Int.ofNat 18388, Int.negSucc 9236, Int.ofNat 3906, Int.negSucc 1427, Int.ofNat 459
],
  [
    Int.negSucc 1673771671946, Int.ofNat 2171694386761, Int.ofNat 707042075301, Int.negSucc 3712166870402, Int.ofNat 5224377731480, Int.negSucc 4452527129581, Int.ofNat 1794984588009, Int.ofNat 1470516629634,
    Int.negSucc 3926348251966, Int.ofNat 4724381089750, Int.negSucc 3887995194698, Int.ofNat 2119820304334, Int.negSucc 318472589221, Int.negSucc 876804311564, Int.ofNat 1286916076084, Int.negSucc 1110826345623,
    Int.ofNat 692968736450, Int.negSucc 310971665827, Int.ofNat 84013759131, Int.ofNat 865495090, Int.negSucc 10472008423, Int.ofNat 1322138491, Int.ofNat 2709698365, Int.negSucc 1052696301,
    Int.negSucc 788476411, Int.ofNat 650461467, Int.ofNat 222627874, Int.negSucc 430300982, Int.ofNat 876968, Int.ofNat 316841600, Int.negSucc 185353195, Int.negSucc 112984452,
    Int.ofNat 209651576, Int.negSucc 68192557, Int.negSucc 92870424, Int.ofNat 109092483, Int.negSucc 16653235, Int.negSucc 57196155, Int.ofNat 48557629, Int.ofNat 2537346,
    Int.negSucc 30416651, Int.ofNat 18292377, Int.ofNat 6792266, Int.negSucc 14757335, Int.ofNat 4909292, Int.ofNat 5292950, Int.negSucc 6198799, Int.ofNat 208291,
    Int.ofNat 3307834, Int.negSucc 1526103, Int.negSucc 1090887, Int.ofNat 2102628, Int.ofNat 357284, Int.negSucc 1978134, Int.ofNat 26043, Int.ofNat 793544,
    Int.negSucc 653175, Int.ofNat 173563, Int.ofNat 715490, Int.negSucc 431814, Int.negSucc 85117, Int.ofNat 434835, Int.negSucc 320197, Int.negSucc 249510,
    Int.ofNat 268278, Int.negSucc 36152, Int.negSucc 120600, Int.ofNat 142109, Int.ofNat 2499, Int.negSucc 81265, Int.ofNat 76931, Int.negSucc 32154,
    Int.negSucc 11894, Int.ofNat 27093, Int.negSucc 25235, Int.ofNat 16241, Int.negSucc 8447, Int.ofNat 3691, Int.negSucc 1390, Int.ofNat 460
],
  [
    Int.negSucc 10024617506612, Int.ofNat 17588781210811, Int.negSucc 11206660068102, Int.ofNat 3412961778136, Int.ofNat 2965757057176, Int.negSucc 6044204640133, Int.ofNat 5561921411221, Int.negSucc 2717579760000,
    Int.negSucc 642370478806, Int.ofNat 2970828996484, Int.negSucc 3612094023688, Int.ofNat 2830343294491, Int.negSucc 1404032954929, Int.ofNat 106631754581, Int.ofNat 636231699922, Int.negSucc 802233059548,
    Int.ofNat 615219386555, Int.negSucc 335370315861, Int.ofNat 124331274918, Int.negSucc 21899791778, Int.negSucc 5077541535, Int.ofNat 2953650040, Int.ofNat 1109476265, Int.negSucc 984832185,
    Int.negSucc 354770355, Int.ofNat 515654787, Int.ofNat 111790967, Int.negSucc 376801635, Int.ofNat 66789734, Int.ofNat 262165730, Int.negSucc 218839912, Int.negSucc 46076613,
    Int.ofNat 190246208, Int.negSucc 103068973, Int.negSucc 56689789, Int.ofNat 109607377, Int.negSucc 41963149, Int.negSucc 41199758, Int.ofNat 56104331, Int.negSucc 14419185,
    Int.negSucc 23139181, Int.ofNat 24750719, Int.negSucc 3174640, Int.negSucc 11364660, Int.ofNat 8296073, Int.ofNat 765183, Int.negSucc 4648260, Int.ofNat 1357262,
    Int.ofNat 2072479, Int.negSucc 1211187, Int.negSucc 1252972, Int.ofNat 2631822, Int.ofNat 74671, Int.negSucc 2776553, Int.ofNat 1200316, Int.ofNat 463192,
    Int.negSucc 1475781, Int.ofNat 1493838, Int.ofNat 331313, Int.negSucc 1448907, Int.ofNat 1080280, Int.ofNat 383491, Int.negSucc 1252832, Int.ofNat 496686,
    Int.ofNat 393819, Int.negSucc 649142, Int.ofNat 305115, Int.ofNat 181506, Int.negSucc 316163, Int.ofNat 210570, Int.negSucc 44211, Int.negSucc 59252,
    Int.ofNat 77528, Int.negSucc 58715, Int.ofNat 32467, Int.negSucc 14757, Int.ofNat 5609, Int.negSucc 1824, Int.ofNat 513, Int.negSucc 123
],
  [
    Int.negSucc 9553311465681, Int.ofNat 17209035197685, Int.negSucc 12267315485617, Int.ofNat 6166851179510, Int.negSucc 1028425847495, Int.negSucc 1733585974401, Int.ofNat 1915150864504, Int.negSucc 386734323390,
    Int.negSucc 1520363941723, Int.ofNat 2715903812495, Int.negSucc 2773797180327, Int.ofNat 1929902308993, Int.negSucc 764339446313, Int.negSucc 183971903764, Int.ofNat 655495949931, Int.negSucc 688153488234,
    Int.ofNat 482931427334, Int.negSucc 242994676635, Int.ofNat 80252940781, Int.negSucc 9844435347, Int.negSucc 4015174193, Int.ofNat 110300841, Int.ofNat 2185399795, Int.negSucc 721389076,
    Int.negSucc 831845432, Int.ofNat 688367969, Int.ofNat 200895860, Int.negSucc 522540254, Int.ofNat 138771347, Int.ofNat 281757774, Int.negSucc 280949708, Int.negSucc 582901,
    Int.ofNat 189531044, Int.negSucc 133941562, Int.negSucc 28627619, Int.ofNat 106435860, Int.negSucc 58594181, Int.negSucc 24915309, Int.ofNat 54075749, Int.negSucc 23425837,
    Int.negSucc 14717767, Int.ofNat 23793399, Int.negSucc 7702077, Int.negSucc 7628959, Int.ofNat 8355110, Int.negSucc 1220479, Int.negSucc 3540163, Int.ofNat 1855686,
    Int.ofNat 1194491, Int.negSucc 1231335, Int.negSucc 356884, Int.ofNat 2252681, Int.negSucc 705969, Int.negSucc 2054626, Int.ofNat 1152895, Int.ofNat 12663,
    Int.negSucc 670114, Int.ofNat 1154684, Int.negSucc 297375, Int.negSucc 543350, Int.ofNat 921125, Int.negSucc 330512, Int.negSucc 588263, Int.ofNat 533655,
    Int.negSucc 104864, Int.negSucc 249463, Int.ofNat 299580, Int.negSucc 74255, Int.negSucc 64789, Int.ofNat 96952, Int.negSucc 58854, Int.ofNat 11295,
    Int.ofNat 8042, Int.negSucc 11801, Int.ofNat 7479, Int.negSucc 3563, Int.ofNat 1303, Int.negSucc 373, Int.ofNat 82, Int.negSucc 9
],
  [
    Int.negSucc 4132950230614, Int.ofNat 6798690183242, Int.negSucc 3098375024003, Int.negSucc 1102884726214, Int.ofNat 3942395124684, Int.negSucc 4344716354462, Int.ofNat 2462857608548, Int.ofNat 546845407055,
    Int.negSucc 3218674393045, Int.ofNat 4511831689473, Int.negSucc 4200142126739, Int.ofNat 2785510534484, Int.negSucc 1084250391788, Int.negSucc 224657727074, Int.ofNat 852569605236, Int.negSucc 888551342090,
    Int.ofNat 614148108097, Int.negSucc 299289763135, Int.ofNat 89091079009, Int.negSucc 1554315943, Int.negSucc 11534008544, Int.ofNat 2199987495, Int.ofNat 3252686115, Int.negSucc 1908254298,
    Int.negSucc 656264639, Int.ofNat 1087761399, Int.negSucc 72921936, Int.negSucc 585169044, Int.ofNat 328287386, Int.ofNat 200474222, Int.negSucc 342626886, Int.ofNat 93034933,
    Int.ofNat 159939755, Int.negSucc 170175346, Int.ofNat 16542324, Int.ofNat 94706022, Int.negSucc 76872967, Int.negSucc 4230898, Int.ofNat 49588206, Int.negSucc 31961841,
    Int.negSucc 6234907, Int.ofNat 22556734, Int.negSucc 11459552, Int.negSucc 4671300, Int.ofNat 8663678, Int.negSucc 2972569, Int.negSucc 2865542, Int.ofNat 2641377,
    Int.ofNat 262343, Int.negSucc 1143217, Int.ofNat 488097, Int.ofNat 1504124, Int.negSucc 1027863, Int.negSucc 1444145, Int.ofNat 869004, Int.ofNat 88830,
    Int.negSucc 332358, Int.ofNat 640503, Int.negSucc 156054, Int.negSucc 158728, Int.ofNat 431697, Int.negSucc 301286, Int.negSucc 241179, Int.ofNat 246938,
    Int.negSucc 97531, Int.negSucc 52548, Int.ofNat 127461, Int.negSucc 37017, Int.negSucc 7544, Int.ofNat 19866, Int.negSucc 11892, Int.negSucc 812,
    Int.ofNat 734, Int.ofNat 560, Int.negSucc 2339, Int.ofNat 2315, Int.negSucc 1585, Int.ofNat 847, Int.negSucc 370, Int.ofNat 139
]
]

private def st_HH_bxc4_p2 : List (List Int) := [
  [
    Int.negSucc 7125913188752, Int.ofNat 12062930604536, Int.negSucc 6380666719733, Int.negSucc 556659208764, Int.ofNat 6183913082434, Int.negSucc 8719811483488, Int.ofNat 7819886355520, Int.negSucc 4507513920375,
    Int.ofNat 510077167903, Int.ofNat 2593906138446, Int.negSucc 3983364972722, Int.ofNat 3727513456213, Int.negSucc 2494671432367, Int.ofNat 1084588165409, Int.negSucc 53374857072, Int.negSucc 422974812250,
    Int.ofNat 464228134891, Int.negSucc 302576239844, Int.ofNat 127827620935, Int.negSucc 24702211225, Int.negSucc 8135408968, Int.ofNat 6326397528, Int.ofNat 614755945, Int.negSucc 2200413956,
    Int.ofNat 407801979, Int.ofNat 794157817, Int.negSucc 419031636, Int.negSucc 320797607, Int.ofNat 416065074, Int.negSucc 1304667, Int.negSucc 292708932, Int.ofNat 197212580,
    Int.ofNat 60650996, Int.negSucc 171179641, Int.ofNat 77940375, Int.ofNat 56538954, Int.negSucc 89705363, Int.ofNat 25768535, Int.ofNat 40257882, Int.negSucc 45457019,
    Int.ofNat 8111067, Int.ofNat 22546611, Int.negSucc 21260154, Int.ofNat 2131436, Int.ofNat 9962787, Int.negSucc 8141795, Int.ofNat 226730, Int.ofNat 3298881,
    Int.negSucc 1527108, Int.negSucc 259016, Int.ofNat 306214, Int.ofNat 1650008, Int.negSucc 1242011, Int.negSucc 1987614, Int.ofNat 2050313, Int.negSucc 431411,
    Int.negSucc 1073489, Int.ofNat 2059578, Int.negSucc 733759, Int.negSucc 1117299, Int.ofNat 1728891, Int.negSucc 530874, Int.negSucc 1129245, Int.ofNat 1124242,
    Int.negSucc 118787, Int.negSucc 637133, Int.ofNat 636431, Int.negSucc 109401, Int.negSucc 261977, Int.ofNat 308688, Int.negSucc 164028, Int.ofNat 8137,
    Int.ofNat 64257, Int.negSucc 71086, Int.ofNat 49089, Int.negSucc 26394, Int.ofNat 11769, Int.negSucc 4490, Int.ofNat 1496, Int.negSucc 438
],
  [
    Int.negSucc 6984389853724, Int.ofNat 12675866542259, Int.negSucc 9183009670395, Int.ofNat 4510020047034, Int.ofNat 49036358003, Int.negSucc 3367178564954, Int.ofNat 4837352278263, Int.negSucc 4507029125634,
    Int.ofNat 2959864759133, Int.negSucc 1017447304700, Int.negSucc 596005269941, Int.ofNat 1483809220421, Int.negSucc 1626687991992, Int.ofNat 1271076146835, Int.negSucc 744183041461, Int.ofNat 296992954673,
    Int.negSucc 36086336351, Int.negSucc 55543942715, Int.ofNat 51949079653, Int.negSucc 22381915396, Int.ofNat 2453634223, Int.ofNat 2673346428, Int.negSucc 974656934, Int.negSucc 578000911,
    Int.ofNat 368886681, Int.ofNat 256554204, Int.negSucc 254778170, Int.negSucc 144711172, Int.ofNat 308089179, Int.negSucc 86535819, Int.negSucc 183902938, Int.ofNat 206409166,
    Int.negSucc 25311350, Int.negSucc 124016122, Int.ofNat 107568402, Int.ofNat 4667217, Int.negSucc 75009013, Int.ofNat 50644420, Int.ofNat 13823769, Int.negSucc 43417948,
    Int.ofNat 23297939, Int.ofNat 10891797, Int.negSucc 22638597, Int.ofNat 9614131, Int.ofNat 6231908, Int.negSucc 9856670, Int.ofNat 2952963, Int.ofNat 3052966,
    Int.negSucc 2934847, Int.ofNat 274080, Int.ofNat 1448566, Int.ofNat 483488, Int.negSucc 1864785, Int.negSucc 619123, Int.ofNat 1571473, Int.negSucc 931459,
    Int.negSucc 36509, Int.ofNat 1460279, Int.negSucc 1214882, Int.negSucc 159716, Int.ofNat 1334015, Int.negSucc 1035882, Int.negSucc 455443, Int.ofNat 994455,
    Int.negSucc 449658, Int.negSucc 288436, Int.ofNat 553039, Int.negSucc 236803, Int.negSucc 115119, Int.ofNat 240416, Int.negSucc 169007, Int.ofNat 40092,
    Int.ofNat 37974, Int.negSucc 58187, Int.ofNat 45619, Int.negSucc 26723, Int.ofNat 12796, Int.negSucc 5209, Int.ofNat 1846, Int.negSucc 576
],
  [
    Int.ofNat 1073853426856, Int.negSucc 1740822379021, Int.ofNat 724591863076, Int.ofNat 403425621199, Int.negSucc 1128197136483, Int.ofNat 1185835677725, Int.negSucc 671560917016, Int.negSucc 58527174221,
    Int.ofNat 610947619219, Int.negSucc 760181087683, Int.ofNat 525453706701, Int.negSucc 102661482816, Int.negSucc 278575121840, Int.ofNat 476221623568, Int.negSucc 475944230219, Int.ofNat 353147624900,
    Int.negSucc 203264826489, Int.ofNat 89202114851, Int.negSucc 27530140754, Int.ofNat 4511307368, Int.ofNat 453733598, Int.negSucc 706008578, Int.ofNat 669961870, Int.negSucc 470446101,
    Int.negSucc 52502083, Int.ofNat 414055943, Int.negSucc 262511694, Int.negSucc 143615814, Int.ofNat 328126989, Int.negSucc 150832145, Int.negSucc 128407290, Int.ofNat 215496607,
    Int.negSucc 82169773, Int.negSucc 84132617, Int.ofNat 119825382, Int.negSucc 35408572, Int.negSucc 51735600, Int.ofNat 61200515, Int.negSucc 11094920, Int.negSucc 30514047,
    Int.ofNat 29012776, Int.negSucc 1729339, Int.negSucc 16387633, Int.ofNat 11986144, Int.ofNat 1568562, Int.negSucc 7991823, Int.ofNat 3705028, Int.ofNat 2310484,
    Int.negSucc 3280121, Int.ofNat 730304, Int.ofNat 2241255, Int.negSucc 1069989, Int.negSucc 1769935, Int.ofNat 737795, Int.ofNat 396090, Int.negSucc 677359,
    Int.ofNat 891764, Int.ofNat 124424, Int.negSucc 897704, Int.ofNat 844363, Int.ofNat 185358, Int.negSucc 1031203, Int.ofNat 450357, Int.ofNat 340338,
    Int.negSucc 581437, Int.ofNat 266554, Int.ofNat 195575, Int.negSucc 298970, Int.ofNat 166136, Int.negSucc 612, Int.negSucc 81249, Int.ofNat 74257,
    Int.negSucc 41235, Int.ofNat 13409, Int.negSucc 642, Int.negSucc 2574, Int.ofNat 2128, Int.negSucc 1119, Int.ofNat 464, Int.negSucc 160
],
  [
    Int.ofNat 4183062294779, Int.negSucc 7716214332496, Int.ofNat 6051608225664, Int.negSucc 4066759191982, Int.ofNat 2483928371535, Int.negSucc 1686315599405, Int.ofNat 1578631131242, Int.negSucc 1731558355177,
    Int.ofNat 1688494481217, Int.negSucc 1231186413625, Int.ofNat 456955754370, Int.ofNat 340941705221, Int.negSucc 878758856834, Int.ofNat 1034971093009, Int.negSucc 875467938264, Int.ofNat 570917607203,
    Int.negSucc 284098638177, Int.ofNat 99371564971, Int.negSucc 18522714275, Int.ofNat 13529238, Int.negSucc 1961453642, Int.ofNat 3152836785, Int.negSucc 814612335, Int.negSucc 1231789224,
    Int.ofNat 1063299831, Int.ofNat 131623276, Int.negSucc 663727071, Int.ofNat 248833516, Int.ofNat 309498216, Int.negSucc 368233062, Int.ofNat 29986112, Int.ofNat 235088368,
    Int.negSucc 190493749, Int.negSucc 18194479, Int.ofNat 136001846, Int.negSucc 84809762, Int.negSucc 25786331, Int.ofNat 70523301, Int.negSucc 31741940, Int.negSucc 21610251,
    Int.ofNat 33914853, Int.negSucc 9402099, Int.negSucc 14162333, Int.ofNat 14510756, Int.negSucc 1006645, Int.negSucc 7942074, Int.ofNat 5105954, Int.ofNat 1624158,
    Int.negSucc 3574288, Int.ofNat 1391731, Int.ofNat 1850967, Int.negSucc 1527145, Int.negSucc 1395981, Int.ofNat 804729, Int.ofNat 478509, Int.negSucc 603287,
    Int.ofNat 505977, Int.ofNat 379321, Int.negSucc 622634, Int.ofNat 279753, Int.ofNat 297890, Int.negSucc 617294, Int.ofNat 41839, Int.ofNat 354369,
    Int.negSucc 258937, Int.negSucc 11676, Int.ofNat 210552, Int.negSucc 121261, Int.negSucc 34805, Int.ofNat 105427, Int.negSucc 83343, Int.ofNat 20262,
    Int.ofNat 21850, Int.negSucc 34227, Int.ofNat 27697, Int.negSucc 16666, Int.ofNat 8171, Int.negSucc 3391, Int.ofNat 1220, Int.negSucc 385
],
  [
    Int.ofNat 3916143389562, Int.negSucc 6649179979140, Int.ofNat 3727995016703, Int.negSucc 590473127493, Int.negSucc 1211944721106, Int.ofNat 938380105000, Int.ofNat 1010835322944, Int.negSucc 3421017721785,
    Int.ofNat 4993650969863, Int.negSucc 5020502173852, Int.ofNat 3637617931710, Int.negSucc 1594471923920, Int.negSucc 240108580034, Int.ofNat 1312437250097, Int.negSucc 1544779303999, Int.ofNat 1215030116203,
    Int.negSucc 704448086443, Int.ofNat 288517797506, Int.negSucc 63239982440, Int.negSucc 8963718148, Int.ofNat 9462932050, Int.ofNat 1942896156, Int.negSucc 4358173147, Int.ofNat 857122474,
    Int.ofNat 1516377770, Int.negSucc 972086002, Int.negSucc 355392421, Int.ofNat 645796858, Int.negSucc 54016162, Int.negSucc 396857642, Int.ofNat 260758450, Int.ofNat 110389515,
    Int.negSucc 249881945, Int.ofNat 95154406, Int.ofNat 97242012, Int.negSucc 126513260, Int.ofNat 24816321, Int.ofNat 61659394, Int.negSucc 55671263, Int.negSucc 472681,
    Int.ofNat 33511924, Int.negSucc 21121694, Int.negSucc 6293825, Int.ofNat 15740758, Int.negSucc 5856331, Int.negSucc 5686443, Int.ofNat 6281066, Int.ofNat 97253,
    Int.negSucc 3413916, Int.ofNat 2036962, Int.ofNat 1514325, Int.negSucc 2179836, Int.negSucc 998812, Int.ofNat 1302497, Int.ofNat 109940, Int.negSucc 647525,
    Int.ofNat 720048, Int.ofNat 241039, Int.negSucc 657774, Int.ofNat 322362, Int.ofNat 259409, Int.negSucc 614669, Int.ofNat 58530, Int.ofNat 387550,
    Int.negSucc 280561, Int.negSucc 33084, Int.ofNat 261930, Int.negSucc 171397, Int.negSucc 22686, Int.ofNat 126572, Int.negSucc 115381, Int.ofNat 44928,
    Int.ofNat 10775, Int.negSucc 32735, Int.ofNat 30211, Int.negSucc 19505, Int.ofNat 10071, Int.negSucc 4369, Int.ofNat 1637, Int.negSucc 537
],
  [
    Int.ofNat 9657192121275, Int.negSucc 16482839827953, Int.ofNat 9207294886494, Int.negSucc 536035348362, Int.negSucc 6141790139051, Int.ofNat 8653091983361, Int.negSucc 6865334500177, Int.ofNat 2438280417957,
    Int.ofNat 2230162550821, Int.negSucc 5210474952872, Int.ofNat 5775303525772, Int.negSucc 4400233652805, Int.ofNat 2206831275847, Int.negSucc 268904582095, Int.negSucc 838339615181, Int.ofNat 1102073818963,
    Int.negSucc 849947639762, Int.ofNat 457824779035, Int.negSucc 160802563749, Int.ofNat 19053401604, Int.ofNat 13995010159, Int.negSucc 5985953410, Int.negSucc 2618721523, Int.ofNat 2808045258,
    Int.ofNat 26469132, Int.negSucc 1073283020, Int.ofNat 278108557, Int.ofNat 458179741, Int.negSucc 301846465, Int.negSucc 189663105, Int.ofNat 317902165, Int.negSucc 58342398,
    Int.negSucc 184644101, Int.ofNat 162479985, Int.ofNat 14219848, Int.negSucc 117386176, Int.ofNat 72149734, Int.ofNat 26539531, Int.negSucc 64976899, Int.ofNat 29668847,
    Int.ofNat 18593404, Int.negSucc 30857791, Int.ofNat 10673680, Int.ofNat 9398144, Int.negSucc 11289404, Int.ofNat 1942847, Int.ofNat 3776407, Int.negSucc 1816912,
    Int.negSucc 1274768, Int.ofNat 1518160, Int.ofNat 1579228, Int.negSucc 3154522, Int.negSucc 596827, Int.ofNat 2663621, Int.negSucc 1589294, Int.negSucc 85662,
    Int.ofNat 1932705, Int.negSucc 1799775, Int.ofNat 19154, Int.ofNat 1738124, Int.negSucc 1606156, Int.negSucc 365543, Int.ofNat 1407228, Int.negSucc 819775,
    Int.negSucc 302992, Int.ofNat 828178, Int.negSucc 452888, Int.negSucc 101959, Int.ofNat 351252, Int.negSucc 278308, Int.ofNat 88264, Int.ofNat 40563,
    Int.negSucc 79737, Int.ofNat 65186, Int.negSucc 38205, Int.ofNat 17899, Int.negSucc 6983, Int.ofNat 2317, Int.negSucc 657, Int.ofNat 159
],
  [
    Int.ofNat 9047993267963, Int.negSucc 15998562806748, Int.ofNat 10488322763908, Int.negSucc 3558120456606, Int.negSucc 2466708984894, Int.ofNat 5890246549117, Int.negSucc 6234852791198, Int.ofNat 4225751568313,
    Int.negSucc 1263660062055, Int.negSucc 1286187238184, Int.ofNat 2627769936619, Int.negSucc 2687373601851, Int.ofNat 1912374882433, Int.negSucc 907033700270, Int.ofNat 123121806312, Int.ofNat 268934395502,
    Int.negSucc 332385711405, Int.ofNat 230271834095, Int.negSucc 105232757424, Int.ofNat 26131439577, Int.ofNat 2591469654, Int.negSucc 4386754210, Int.ofNat 438959694, Int.ofNat 891473696,
    Int.negSucc 160123772, Int.negSucc 326671269, Int.ofNat 21974223, Int.ofNat 327404466, Int.negSucc 213159866, Int.negSucc 134316752, Int.ofNat 272792075, Int.negSucc 110071571,
    Int.negSucc 110200500, Int.ofNat 158198454, Int.negSucc 42625740, Int.negSucc 74053764, Int.ofNat 83573579, Int.negSucc 12708303, Int.negSucc 45477252, Int.ofNat 42785686,
    Int.negSucc 3939606, Int.negSucc 23371030, Int.ofNat 19754696, Int.negSucc 1301306, Int.negSucc 9660522, Int.ofNat 6812707, Int.ofNat 263779, Int.negSucc 2475962,
    Int.ofNat 968551, Int.ofNat 1157094, Int.negSucc 211399, Int.negSucc 2563151, Int.ofNat 819027, Int.ofNat 1479769, Int.negSucc 1566859, Int.ofNat 978261,
    Int.ofNat 603098, Int.negSucc 1593450, Int.ofNat 1238600, Int.ofNat 399286, Int.negSucc 1676846, Int.ofNat 832954, Int.ofNat 576756, Int.negSucc 1036769,
    Int.ofNat 446213, Int.ofNat 366163, Int.negSucc 532525, Int.ofNat 223017, Int.ofNat 106547, Int.negSucc 217592, Int.ofNat 142768, Int.negSucc 33599,
    Int.negSucc 31648, Int.ofNat 45957, Int.negSucc 34948, Int.ofNat 19851, Int.negSucc 9216, Int.ofNat 3643, Int.negSucc 1252, Int.ofNat 379
],
  [
    Int.ofNat 4178015517020, Int.negSucc 7453268151927, Int.ofNat 5083621462886, Int.negSucc 2109119025854, Int.negSucc 467409353461, Int.ofNat 1920825133043, Int.negSucc 2058411913557, Int.ofNat 1209484558578,
    Int.ofNat 9408477035, Int.negSucc 1008567584351, Int.ofNat 1458425662033, Int.negSucc 1351723795772, Int.ofNat 907219988242, Int.negSucc 402251901181, Int.ofNat 33599343606, Int.ofNat 136388468238,
    Int.negSucc 151763284965, Int.ofNat 96746747679, Int.negSucc 39023024072, Int.ofNat 7170258058, Int.ofNat 1288065504, Int.ofNat 72030269, Int.negSucc 1439329432, Int.ofNat 584026989,
    Int.ofNat 675879444, Int.negSucc 809162274, Int.ofNat 66233899, Int.ofNat 510212650, Int.negSucc 415031060, Int.negSucc 38922408, Int.ofNat 309153467, Int.negSucc 212356891,
    Int.negSucc 37728016, Int.ofNat 164062657, Int.negSucc 98963485, Int.negSucc 28913903, Int.ofNat 83365033, Int.negSucc 43030922, Int.negSucc 20144394, Int.ofNat 41325115,
    Int.negSucc 18016706, Int.negSucc 11662212, Int.ofNat 18689842, Int.negSucc 6536730, Int.negSucc 6145538, Int.ofNat 7372994, Int.negSucc 1000310, Int.negSucc 2766571,
    Int.ofNat 2328086, Int.ofNat 527015, Int.negSucc 1773400, Int.negSucc 822009, Int.ofNat 984812, Int.ofNat 290093, Int.negSucc 411936, Int.ofNat 586719,
    Int.negSucc 149770, Int.negSucc 339131, Int.ofNat 713567, Int.negSucc 399330, Int.negSucc 586324, Int.ofNat 660775, Int.negSucc 79046, Int.negSucc 412112,
    Int.ofNat 419923, Int.negSucc 6393, Int.negSucc 242380, Int.ofNat 208470, Int.negSucc 50914, Int.negSucc 65957, Int.ofNat 81763, Int.negSucc 48661,
    Int.ofNat 13429, Int.ofNat 4281, Int.negSucc 7910, Int.ofNat 5794, Int.negSucc 3050, Int.ofNat 1298, Int.negSucc 467, Int.ofNat 145
]
]

private def st_HH_bxc4_p3 : List (List Int) := [
  [
    Int.negSucc 927486359517, Int.ofNat 1875376525906, Int.negSucc 1959846047294, Int.ofNat 2142037307363, Int.negSucc 2391694494585, Int.ofNat 2575378009488, Int.negSucc 2502014715693, Int.ofNat 2035141975895,
    Int.negSucc 1196227077892, Int.ofNat 182780009531, Int.ofNat 717887576242, Int.negSucc 1267274565147, Int.ofNat 1381976184767, Int.negSucc 1149345177672, Int.ofNat 755965175292, Int.negSucc 383451981586,
    Int.ofNat 134390454197, Int.negSucc 19208457383, Int.negSucc 8234915872, Int.ofNat 2439885809, Int.ofNat 3789094814, Int.negSucc 2717648498, Int.negSucc 792593193, Int.ofNat 1964635337,
    Int.negSucc 676971091, Int.negSucc 719157004, Int.ofNat 794467536, Int.negSucc 10920154, Int.negSucc 513734296, Int.ofNat 345121920, Int.ofNat 108911448, Int.negSucc 309718125,
    Int.ofNat 152090593, Int.ofNat 89849242, Int.negSucc 159163816, Int.ofNat 54843676, Int.ofNat 61668868, Int.negSucc 75686661, Int.ofNat 12492770, Int.ofNat 39295046,
    Int.negSucc 34949261, Int.negSucc 607768, Int.ofNat 21636237, Int.negSucc 14492796, Int.negSucc 3107395, Int.ofNat 10294100, Int.negSucc 4280285, Int.negSucc 2506794,
    Int.ofNat 3814953, Int.negSucc 617714, Int.negSucc 2015465, Int.negSucc 365158, Int.ofNat 1313254, Int.ofNat 233906, Int.negSucc 941611, Int.ofNat 1051819,
    Int.ofNat 35009, Int.negSucc 1071506, Int.ofNat 1079409, Int.negSucc 44989, Int.negSucc 1180922, Int.ofNat 842644, Int.ofNat 274414, Int.negSucc 786495,
    Int.ofNat 456995, Int.ofNat 201932, Int.negSucc 429697, Int.ofNat 218738, Int.ofNat 63962, Int.negSucc 184502, Int.ofNat 134672, Int.negSucc 37018,
    Int.negSucc 27831, Int.ofNat 45462, Int.negSucc 36414, Int.ofNat 21507, Int.negSucc 10321, Int.ofNat 4198, Int.negSucc 1479, Int.ofNat 458
],
  [
    Int.negSucc 2640654189388, Int.ofNat 4500672261130, Int.negSucc 2624370352760, Int.ofNat 761539331502, Int.ofNat 12467004656, Int.ofNat 708073944006, Int.negSucc 2452960485124, Int.ofNat 4196412219754,
    Int.negSucc 4968837814260, Int.ofNat 4371055830039, Int.negSucc 2707795919299, Int.ofNat 723320912711, Int.ofNat 842984579853, Int.negSucc 1601410930931, Int.ofNat 1595012528729, Int.negSucc 1145832501489,
    Int.ofNat 614733671165, Int.negSucc 228380498240, Int.ofNat 39527326369, Int.ofNat 10777601550, Int.negSucc 5256437488, Int.negSucc 4146497357, Int.ofNat 3824805389, Int.ofNat 359803846,
    Int.negSucc 2007648978, Int.ofNat 754480687, Int.ofNat 669509805, Int.negSucc 705474729, Int.negSucc 63514807, Int.ofNat 481204697, Int.negSucc 236302875, Int.negSucc 175450748,
    Int.ofNat 272901195, Int.negSucc 68274818, Int.negSucc 129037058, Int.ofNat 130095829, Int.negSucc 5781942, Int.negSucc 77021906, Int.ofNat 54656496, Int.ofNat 11380450,
    Int.negSucc 41043697, Int.ofNat 20026205, Int.ofNat 10764100, Int.negSucc 18318336, Int.ofNat 4874319, Int.ofNat 7457589, Int.negSucc 5991798, Int.negSucc 888084,
    Int.ofNat 4165656, Int.negSucc 1670732, Int.negSucc 2653232, Int.ofNat 1302094, Int.ofNat 1184801, Int.negSucc 917892, Int.ofNat 85172, Int.ofNat 877147,
    Int.negSucc 630832, Int.negSucc 273379, Int.ofNat 774489, Int.negSucc 454423, Int.negSucc 565961, Int.ofNat 654369, Int.ofNat 52988, Int.negSucc 482951,
    Int.ofNat 323805, Int.ofNat 160315, Int.negSucc 348889, Int.ofNat 163984, Int.ofNat 93222, Int.negSucc 203719, Int.ofNat 147842, Int.negSucc 39875,
    Int.negSucc 34442, Int.ofNat 56330, Int.negSucc 46408, Int.ofNat 28330, Int.negSucc 14086, Int.ofNat 5944, Int.negSucc 2176, Int.ofNat 701
],
  [
    Int.negSucc 12642191915379, Int.ofNat 21811745768836, Int.negSucc 12881966601665, Int.ofNat 2213834978512, Int.ofNat 6063639890025, Int.negSucc 9310575385597, Int.ofNat 7373706461612, Int.negSucc 2270824264149,
    Int.negSucc 3102920126746, Int.ofNat 6441923260614, Int.negSucc 6908073203448, Int.ofNat 5111277004749, Int.negSucc 2418091624865, Int.ofNat 108515756009, Int.ofNat 1158519585686, Int.negSucc 1404467536058,
    Int.ofNat 1048630713448, Int.negSucc 550629730793, Int.ofNat 187162036323, Int.negSucc 19698072165, Int.negSucc 16212685523, Int.ofNat 5252061473, Int.ofNat 4390986058, Int.negSucc 3501774102,
    Int.negSucc 448334473, Int.ofNat 1644582983, Int.negSucc 424990638, Int.negSucc 622253339, Int.ofNat 446339385, Int.ofNat 194304666, Int.negSucc 387289521, Int.ofNat 85850751,
    Int.ofNat 209475129, Int.negSucc 189900587, Int.negSucc 14842252, Int.ofNat 133980444, Int.negSucc 79484217, Int.negSucc 33369019, Int.ofNat 74462114, Int.negSucc 30754817,
    Int.negSucc 24613710, Int.ofNat 35895826, Int.negSucc 11431123, Int.negSucc 11843218, Int.ofNat 13067738, Int.negSucc 1857707, Int.negSucc 3531841, Int.ofNat 1721281,
    Int.ofNat 1689401, Int.negSucc 1566803, Int.negSucc 2832227, Int.ofNat 2679361, Int.ofNat 1082681, Int.negSucc 2536679, Int.ofNat 1862774, Int.ofNat 419213,
    Int.negSucc 2175305, Int.ofNat 1951555, Int.ofNat 227370, Int.negSucc 2318309, Int.ofNat 1524927, Int.ofNat 717396, Int.negSucc 1710699, Int.ofNat 822029,
    Int.ofNat 628110, Int.negSucc 1041754, Int.ofNat 452448, Int.ofNat 255678, Int.negSucc 513727, Int.ofNat 350131, Int.negSucc 82472, Int.negSucc 84590,
    Int.ofNat 124043, Int.negSucc 95434, Int.ofNat 54442, Int.negSucc 25140, Int.ofNat 9752, Int.negSucc 3234, Int.ofNat 923, Int.negSucc 227
],
  [
    Int.negSucc 7253064461683, Int.ofNat 12739737200921, Int.negSucc 8086177980781, Int.ofNat 2200439711675, Int.ofNat 2959688492213, Int.negSucc 5923014327390, Int.ofNat 6214222839182, Int.negSucc 4383389626924,
    Int.ofNat 1604969829181, Int.ofNat 908060360441, Int.negSucc 2381344350258, Int.ofNat 2659109739785, Int.negSucc 2077530139243, Int.ofNat 1168780504138, Int.negSucc 377697193130, Int.negSucc 84563987523,
    Int.ofNat 229721360275, Int.negSucc 187334124850, Int.ofNat 92416319039, Int.negSucc 22940893713, Int.negSucc 4362636257, Int.ofNat 5668876315, Int.negSucc 594705119, Int.negSucc 1574988584,
    Int.ofNat 802105330, Int.ofNat 208895726, Int.negSucc 259999317, Int.negSucc 119513186, Int.ofNat 202706830, Int.ofNat 41374957, Int.negSucc 220976564, Int.ofNat 133377584,
    Int.ofNat 69486100, Int.negSucc 151168930, Int.ofNat 64110493, Int.ofNat 57481179, Int.negSucc 86777410, Int.ofNat 24892850, Int.ofNat 41445196, Int.negSucc 48576967,
    Int.ofNat 9860008, Int.ofNat 23756544, Int.negSucc 25507839, Int.ofNat 5299526, Int.ofNat 10271198, Int.negSucc 9396935, Int.ofNat 2399915, Int.ofNat 2132808,
    Int.negSucc 1556307, Int.negSucc 1227492, Int.negSucc 545348, Int.ofNat 2428578, Int.negSucc 940055, Int.negSucc 838370, Int.ofNat 2023590, Int.negSucc 1529769,
    Int.negSucc 75345, Int.ofNat 1822872, Int.negSucc 2092025, Int.negSucc 75919, Int.ofNat 1897790, Int.negSucc 1524481, Int.negSucc 215166, Int.ofNat 1355350,
    Int.negSucc 904299, Int.negSucc 129809, Int.ofNat 652377, Int.negSucc 492316, Int.ofNat 85714, Int.ofNat 160313, Int.negSucc 184284, Int.ofNat 102798,
    Int.negSucc 25399, Int.negSucc 11590, Int.ofNat 18213, Int.negSucc 12972, Int.ofNat 6786, Int.negSucc 2893, Int.ofNat 1049, Int.negSucc 331
],
  [
    Int.negSucc 3166052410617, Int.ofNat 5656544093557, Int.negSucc 3856629765134, Int.ofNat 1521309077841, Int.ofNat 631074916152, Int.negSucc 2023220193050, Int.ofNat 2410938858896, Int.negSucc 1923185025268,
    Int.ofNat 950374452806, Int.ofNat 51174929704, Int.negSucc 742360388499, Int.ofNat 996495461502, Int.negSucc 884773154339, Int.ofNat 585035534008, Int.negSucc 274666395454, Int.ofNat 60091767504,
    Int.ofNat 37143682272, Int.negSucc 51384573306, Int.ofNat 31164120149, Int.negSucc 10274357205, Int.ofNat 401298260, Int.ofNat 1099879877, Int.negSucc 189610328, Int.negSucc 50119301,
    Int.negSucc 309249344, Int.ofNat 358229571, Int.ofNat 52560298, Int.negSucc 405060028, Int.ofNat 325854421, Int.ofNat 32120619, Int.negSucc 273987189, Int.ofNat 214127322,
    Int.ofNat 7773492, Int.negSucc 149086104, Int.ofNat 114880597, Int.ofNat 4190035, Int.negSucc 74513024, Int.ofNat 53087488, Int.ofNat 7010483, Int.negSucc 37519873,
    Int.ofNat 22144158, Int.ofNat 7079866, Int.negSucc 19022325, Int.ofNat 9185732, Int.ofNat 5103621, Int.negSucc 8230007, Int.ofNat 3046625, Int.ofNat 2399643,
    Int.negSucc 3147125, Int.negSucc 510309, Int.ofNat 1376075, Int.negSucc 4719, Int.negSucc 169173, Int.ofNat 426792, Int.negSucc 140401, Int.negSucc 156693,
    Int.ofNat 323509, Int.negSucc 174639, Int.negSucc 364304, Int.ofNat 187793, Int.ofNat 141969, Int.negSucc 177839, Int.ofNat 19078, Int.ofNat 165109,
    Int.negSucc 48509, Int.negSucc 127633, Int.ofNat 127041, Int.ofNat 8089, Int.negSucc 128117, Int.ofNat 133079, Int.negSucc 61542, Int.negSucc 11845,
    Int.ofNat 47284, Int.negSucc 47946, Int.ofNat 33384, Int.negSucc 18415, Int.ofNat 8499, Int.negSucc 3374, Int.ofNat 1172, Int.negSucc 360
],
  [
    Int.ofNat 3988690520757, Int.negSucc 7068326225605, Int.ofNat 4778976949782, Int.negSucc 2174101622301, Int.ofNat 354108288877, Int.ofNat 118078718948, Int.ofNat 558399124916, Int.negSucc 1640906464451,
    Int.ofNat 2325921020837, Int.negSucc 2183604668215, Int.ofNat 1308038572305, Int.negSucc 154068263511, Int.negSucc 780771777677, Int.ofNat 1216476653976, Int.negSucc 1165262800995, Int.ofNat 833285816024,
    Int.negSucc 456772272731, Int.ofNat 183227504122, Int.negSucc 44811418416, Int.ofNat 1061860980, Int.ofNat 2487367715, Int.ofNat 440587393, Int.negSucc 336968002, Int.negSucc 735157971,
    Int.ofNat 485295536, Int.ofNat 463542100, Int.negSucc 706599040, Int.ofNat 94490745, Int.ofNat 494763233, Int.negSucc 444933453, Int.negSucc 20942366, Int.ofNat 329170021,
    Int.negSucc 236247499, Int.negSucc 38483128, Int.ofNat 177892628, Int.negSucc 102734137, Int.negSucc 37504588, Int.ofNat 87416308, Int.negSucc 34835359, Int.negSucc 30752468,
    Int.ofNat 41390135, Int.negSucc 8272144, Int.negSucc 20440229, Int.ofNat 18858812, Int.negSucc 234636, Int.negSucc 10184189, Int.ofNat 6833131, Int.ofNat 882877,
    Int.negSucc 3868342, Int.ofNat 319490, Int.ofNat 1434655, Int.ofNat 660211, Int.negSucc 1215235, Int.ofNat 394153, Int.ofNat 982999, Int.negSucc 1423796,
    Int.ofNat 524347, Int.ofNat 884519, Int.negSucc 1703026, Int.ofNat 503467, Int.ofNat 1144040, Int.negSucc 1330327, Int.ofNat 220224, Int.ofNat 884122,
    Int.negSucc 875513, Int.ofNat 129712, Int.ofNat 446822, Int.negSucc 488272, Int.ofNat 201385, Int.ofNat 58981, Int.negSucc 150333, Int.ofNat 119164,
    Int.negSucc 56867, Int.ofNat 13819, Int.ofNat 3623, Int.negSucc 6333, Int.ofNat 4287, Int.negSucc 2101, Int.ofNat 836, Int.negSucc 283
],
  [
    Int.ofNat 7997897162911, Int.negSucc 13860292946485, Int.ofNat 8441467002892, Int.negSucc 2174746211522, Int.negSucc 2329250429376, Int.ofNat 3568576782407, Int.negSucc 1745580497318, Int.negSucc 1577727304081,
    Int.ofNat 4461458113160, Int.negSucc 5589271048316, Int.ofNat 4758724715821, Int.negSucc 2707505466163, Int.ofNat 517196616886, Int.ofNat 989494046239, Int.negSucc 1544461237749, Int.ofNat 1363089992389,
    Int.negSucc 863353327979, Int.ofNat 394528418842, Int.negSucc 112320021895, Int.ofNat 5220970542, Int.ofNat 8617503658, Int.ofNat 569147322, Int.negSucc 3538357729, Int.ofNat 338729788,
    Int.ofNat 1908545803, Int.negSucc 1013258997, Int.negSucc 682614595, Int.ofNat 1008672756, Int.negSucc 142887481, Int.negSucc 572213732, Int.ofNat 464158218, Int.ofNat 62651203,
    Int.negSucc 340760480, Int.ofNat 192930829, Int.ofNat 82044210, Int.negSucc 176138216, Int.ofNat 69811048, Int.ofNat 59617874, Int.negSucc 82649871, Int.ofNat 20204337,
    Int.ofNat 34239990, Int.negSucc 33737660, Int.ofNat 2718621, Int.ofNat 16285526, Int.negSucc 10151390, Int.negSucc 2837482, Int.ofNat 5937901, Int.negSucc 653450,
    Int.negSucc 3866600, Int.ofNat 1370824, Int.ofNat 2759541, Int.negSucc 2158967, Int.negSucc 77802, Int.ofNat 1823556, Int.negSucc 1536778, Int.ofNat 87624,
    Int.ofNat 965678, Int.negSucc 1161289, Int.ofNat 207117, Int.ofNat 533251, Int.negSucc 606263, Int.ofNat 309405, Int.ofNat 149593, Int.negSucc 342137,
    Int.ofNat 300607, Int.negSucc 128319, Int.negSucc 90104, Int.ofNat 234947, Int.negSucc 253772, Int.ofNat 159221, Int.negSucc 28635, Int.negSucc 65684,
    Int.ofNat 98922, Int.negSucc 87167, Int.ofNat 58530, Int.negSucc 32324, Int.ofNat 15204, Int.negSucc 6212, Int.ofNat 2233, Int.negSucc 712
],
  [
    Int.ofNat 12716216276554, Int.negSucc 22039471230995, Int.ofNat 13242105941165, Int.negSucc 2523009053589, Int.negSucc 6164367348558, Int.ofNat 10137257890903, Int.negSucc 8970284804640, Int.ofNat 4326173187474,
    Int.ofNat 1132917717047, Int.negSucc 5081942109254, Int.ofNat 6431499036312, Int.negSucc 5454019880684, Int.ofNat 3263697930148, Int.negSucc 1070471689484, Int.negSucc 369482127938, Int.ofNat 905603463074,
    Int.negSucc 810427393494, Int.ofNat 474968663699, Int.negSucc 180207787887, Int.ofNat 26638635993, Int.ofNat 13289887952, Int.negSucc 5808962082, Int.negSucc 3798371320, Int.ofNat 3628121766,
    Int.ofNat 416803242, Int.negSucc 2020105585, Int.ofNat 738839255, Int.ofNat 754065526, Int.negSucc 836710545, Int.ofNat 21173237, Int.ofNat 508297751, Int.negSucc 337746262,
    Int.negSucc 95626546, Int.ofNat 271443954, Int.negSucc 119705317, Int.negSucc 88286933, Int.ofNat 131988043, Int.negSucc 32021077, Int.negSucc 62770539, Int.ofNat 63715861,
    Int.negSucc 5291745, Int.negSucc 36408346, Int.ofNat 30384034, Int.negSucc 479076, Int.negSucc 16318623, Int.ofNat 11676005, Int.negSucc 680025, Int.negSucc 4693138,
    Int.ofNat 2244764, Int.ofNat 132020, Int.ofNat 1284078, Int.negSucc 1097451, Int.negSucc 507730, Int.ofNat 2079080, Int.negSucc 1965924, Int.ofNat 139594,
    Int.ofNat 1960853, Int.negSucc 2569061, Int.ofNat 177343, Int.ofNat 2402746, Int.negSucc 2051438, Int.negSucc 441662, Int.ofNat 2065657, Int.negSucc 1180134,
    Int.negSucc 661547, Int.ofNat 1369506, Int.negSucc 666261, Int.negSucc 369783, Int.ofNat 808144, Int.negSucc 594335, Int.ofNat 159129, Int.ofNat 145340,
    Int.negSucc 237093, Int.ofNat 196809, Int.negSucc 121133, Int.ofNat 60732, Int.negSucc 25832, Int.ofNat 9529, Int.negSucc 3090, Int.ofNat 888
]
]

private def st_HH_bxc4_p4 : List (List Int) := [
  [
    Int.ofNat 1788541999043, Int.negSucc 3262323498965, Int.ofNat 2282466159397, Int.negSucc 618029719972, Int.negSucc 1553385886016, Int.ofNat 3758655082128, Int.negSucc 5340066646691, Int.ofNat 5744830425313,
    Int.negSucc 4818750277511, Int.ofNat 2910642795881, Int.negSucc 713489886673, Int.negSucc 1063105284890, Int.ofNat 1996538458722, Int.negSucc 2071324062305, Int.ofNat 1583833572757, Int.negSucc 926521876178,
    Int.ofNat 392145490948, Int.negSucc 91156748708, Int.negSucc 13944787066, Int.ofNat 18776130569, Int.negSucc 1382162782, Int.negSucc 5446331756, Int.ofNat 2103588442, Int.ofNat 1791970726,
    Int.negSucc 1881939436, Int.ofNat 652010, Int.ofNat 969630865, Int.negSucc 452767246, Int.negSucc 348724765, Int.ofNat 460619858, Int.negSucc 25425681, Int.negSucc 298328265,
    Int.ofNat 209579076, Int.ofNat 62393585, Int.negSucc 180295775, Int.ofNat 79247805, Int.ofNat 64810703, Int.negSucc 95014660, Int.ofNat 19746026, Int.ofNat 49555940,
    Int.negSucc 47331335, Int.ofNat 759467, Int.ofNat 31252108, Int.negSucc 22954657, Int.negSucc 2263764, Int.ofNat 14134545, Int.negSucc 9182660, Int.negSucc 985408,
    Int.ofNat 3915348, Int.negSucc 540253, Int.negSucc 314972, Int.negSucc 877233, Int.ofNat 1825559, Int.negSucc 511405, Int.negSucc 1739721, Int.ofNat 2664631,
    Int.negSucc 1370091, Int.negSucc 1843211, Int.ofNat 3294291, Int.negSucc 1142903, Int.negSucc 2068217, Int.ofNat 2784192, Int.negSucc 498303, Int.negSucc 1756135,
    Int.ofNat 1787337, Int.negSucc 286311, Int.negSucc 937573, Int.ofNat 1041653, Int.negSucc 456561, Int.negSucc 101205, Int.ofNat 317608, Int.negSucc 271755,
    Int.ofNat 147134, Int.negSucc 52225, Int.ofNat 7401, Int.ofNat 5331, Int.negSucc 5423, Int.ofNat 3025, Int.negSucc 1288, Int.ofNat 455
],
  [
    Int.negSucc 12091045992417, Int.ofNat 21000596260917, Int.negSucc 12829393535485, Int.ofNat 3091461236099, Int.ofNat 4436914763993, Int.negSucc 7382157289869, Int.ofNat 5671519842272, Int.negSucc 1202820052563,
    Int.negSucc 3379542521599, Int.ofNat 6036223343890, Int.negSucc 6106182051721, Int.ofNat 4237606827626, Int.negSucc 1714479185346, Int.negSucc 322659883036, Int.ofNat 1340351856660, Int.negSucc 1427603219679,
    Int.ofNat 1008661530611, Int.negSucc 509738006983, Int.ofNat 167389857662, Int.negSucc 17172794617, Int.negSucc 12750108170, Int.ofNat 3063067238, Int.ofNat 4089204751, Int.negSucc 2411878646,
    Int.negSucc 943951418, Int.ofNat 1491709327, Int.negSucc 193526400, Int.negSucc 612135725, Int.ofNat 312946303, Int.ofNat 226657713, Int.negSucc 280126266, Int.negSucc 29272000,
    Int.ofNat 220716661, Int.negSucc 113397449, Int.negSucc 86894825, Int.ofNat 142146151, Int.negSucc 42200997, Int.negSucc 65251475, Int.ofNat 73738744, Int.negSucc 11683186,
    Int.negSucc 35266711, Int.ofNat 30067864, Int.ofNat 1207446, Int.negSucc 16872523, Int.ofNat 8236675, Int.ofNat 4392536, Int.negSucc 6616242, Int.negSucc 180915,
    Int.ofNat 4165200, Int.negSucc 820211, Int.negSucc 2763693, Int.ofNat 3327118, Int.negSucc 203279, Int.negSucc 2875580, Int.ofNat 2837992, Int.negSucc 466283,
    Int.negSucc 2306957, Int.ofNat 2671440, Int.negSucc 529832, Int.negSucc 1868291, Int.ofNat 2180032, Int.negSucc 269273, Int.negSucc 1403419, Int.ofNat 1334452,
    Int.negSucc 199797, Int.negSucc 662107, Int.ofNat 719294, Int.negSucc 337106, Int.negSucc 9898, Int.ofNat 151260, Int.negSucc 149359, Int.ofNat 103751,
    Int.negSucc 63705, Int.ofNat 37746, Int.negSucc 21650, Int.ofNat 11594, Int.negSucc 5613, Int.ofNat 2418, Int.negSucc 922, Int.ofNat 312
],
  [
    Int.negSucc 7033696668931, Int.ofNat 12279505347441, Int.negSucc 7635471348009, Int.ofNat 1949143745270, Int.ofNat 2720220090005, Int.negSucc 4971923910517, Int.ofNat 4572344944006, Int.negSucc 2363020256050,
    Int.negSucc 303531178727, Int.ofNat 2249215358663, Int.negSucc 2924435312598, Int.ofNat 2464881083035, Int.negSucc 1422721149969, Int.ofNat 390461844762, Int.ofNat 269514393475, Int.negSucc 493558708007,
    Int.ofNat 421027156097, Int.negSucc 242997307891, Int.ofNat 92724809664, Int.negSucc 14955681334, Int.negSucc 6153560869, Int.ofNat 3426441021, Int.ofNat 1167429852, Int.negSucc 1606744828,
    Int.ofNat 182334780, Int.ofNat 480868086, Int.negSucc 155319823, Int.negSucc 201350920, Int.ofNat 105921597, Int.ofNat 160841704, Int.negSucc 205156241, Int.ofNat 14064795,
    Int.ofNat 156012020, Int.negSucc 136401988, Int.negSucc 5194575, Int.ofNat 100776186, Int.negSucc 77692003, Int.negSucc 5158858, Int.ofNat 54201281, Int.negSucc 38737066,
    Int.negSucc 2891277, Int.ofNat 24455327, Int.negSucc 15464873, Int.negSucc 2859198, Int.ofNat 10131189, Int.negSucc 4940370, Int.negSucc 2735948, Int.ofNat 3778159,
    Int.negSucc 959004, Int.negSucc 454864, Int.ofNat 1275461, Int.negSucc 212125, Int.negSucc 945516, Int.ofNat 495412, Int.ofNat 321176, Int.negSucc 749330,
    Int.ofNat 362590, Int.ofNat 168974, Int.negSucc 632191, Int.ofNat 583960, Int.ofNat 163077, Int.negSucc 573920, Int.ofNat 340350, Int.ofNat 43311,
    Int.negSucc 182243, Int.ofNat 130396, Int.negSucc 110735, Int.ofNat 139501, Int.negSucc 126702, Int.ofNat 47611, Int.ofNat 43514, Int.negSucc 93445,
    Int.ofNat 94378, Int.negSucc 68785, Int.ofNat 40125, Int.negSucc 19605, Int.ofNat 8227, Int.negSucc 3013, Int.ofNat 973, Int.negSucc 279
],
  [
    Int.negSucc 6911018261493, Int.ofNat 12092026697307, Int.negSucc 7572872238707, Int.ofNat 1967755847340, Int.ofNat 2755389392884, Int.negSucc 5198766692564, Int.ofNat 5034583016429, Int.negSucc 2969801396623,
    Int.ofNat 264123454539, Int.ofNat 1902100324033, Int.negSucc 2888490925349, Int.ofNat 2707464930870, Int.negSucc 1821184781221, Int.ofNat 801618531533, Int.negSucc 52552940317, Int.negSucc 295657853794,
    Int.ofNat 328314595808, Int.negSucc 213685615933, Int.ofNat 89587028926, Int.negSucc 17132850540, Int.negSucc 5257356206, Int.ofNat 3684318602, Int.ofNat 837652710, Int.negSucc 1413167356,
    Int.negSucc 44929320, Int.ofNat 679318086, Int.negSucc 113504095, Int.negSucc 491494422, Int.ofNat 397022078, Int.ofNat 104750102, Int.negSucc 382660011, Int.ofNat 227394177,
    Int.ofNat 83251234, Int.negSucc 215803274, Int.ofNat 112339426, Int.ofNat 51105432, Int.negSucc 107922740, Int.ofNat 48211655, Int.ofNat 30391130, Int.negSucc 51212521,
    Int.ofNat 18823906, Int.ofNat 16664890, Int.negSucc 22276535, Int.ofNat 6255104, Int.ofNat 7981550, Int.negSucc 9181967, Int.ofNat 1645391, Int.ofNat 3013708,
    Int.negSucc 2364025, Int.ofNat 1598259, Int.negSucc 638436, Int.negSucc 344670, Int.ofNat 765738, Int.negSucc 1136035, Int.ofNat 1072140, Int.negSucc 212166,
    Int.negSucc 1488930, Int.ofNat 1857574, Int.negSucc 186193, Int.negSucc 1537697, Int.ofNat 1615632, Int.negSucc 64933, Int.negSucc 1302941, Int.ofNat 1183688,
    Int.negSucc 67000, Int.negSucc 811266, Int.ofNat 834987, Int.negSucc 320611, Int.negSucc 155215, Int.ofNat 323661, Int.negSucc 254958, Int.ofNat 120963,
    Int.negSucc 25823, Int.negSucc 13353, Int.ofNat 18659, Int.negSucc 12596, Int.ofNat 6323, Int.negSucc 2601, Int.ofNat 913, Int.negSucc 279
],
  [
    Int.ofNat 5648761684903, Int.negSucc 9866735518624, Int.ofNat 6287941467423, Int.negSucc 2294349483999, Int.negSucc 330920335473, Int.ofNat 696231904707, Int.ofNat 828473085612, Int.negSucc 2972243446246,
    Int.ofNat 4364305708061, Int.negSucc 4262925262886, Int.ofNat 2816963117037, Int.negSucc 802989797040, Int.negSucc 906977465076, Int.ofNat 1793936472891, Int.negSucc 1836132196327, Int.ofNat 1358711064680,
    Int.negSucc 761065618436, Int.ofNat 308202954199, Int.negSucc 72780809300, Int.negSucc 2183798827, Int.ofNat 6153348337, Int.ofNat 1535204610, Int.negSucc 2401459111, Int.negSucc 239840137,
    Int.ofNat 1120142191, Int.negSucc 55649816, Int.negSucc 709126217, Int.ofNat 273803589, Int.ofNat 466609697, Int.negSucc 540102144, Int.ofNat 20326414, Int.ofNat 392140447,
    Int.negSucc 311126091, Int.negSucc 35825777, Int.ofNat 230715866, Int.negSucc 141151782, Int.negSucc 47431410, Int.ofNat 120665875, Int.negSucc 51185571, Int.negSucc 41288497,
    Int.ofNat 59858129, Int.negSucc 14638294, Int.negSucc 26869516, Int.ofNat 26724743, Int.negSucc 2147598, Int.negSucc 13475469, Int.ofNat 9144412, Int.ofNat 1518007,
    Int.negSucc 4450617, Int.ofNat 1107346, Int.ofNat 1506845, Int.negSucc 508170, Int.negSucc 1783127, Int.ofNat 1725038, Int.ofNat 508234, Int.negSucc 2790053,
    Int.ofNat 2153343, Int.ofNat 923246, Int.negSucc 2954161, Int.ofNat 1858750, Int.ofNat 1044341, Int.negSucc 2390056, Int.ofNat 1142895, Int.ofNat 736938,
    Int.negSucc 1341482, Int.ofNat 674924, Int.ofNat 136302, Int.negSucc 402194, Int.ofNat 239162, Int.negSucc 25867, Int.negSucc 51646, Int.ofNat 24594,
    Int.ofNat 20301, Int.negSucc 39807, Int.ofNat 35500, Int.negSucc 22694, Int.ofNat 11609, Int.negSucc 4983, Int.ofNat 1842, Int.negSucc 595
],
  [
    Int.ofNat 14583691641228, Int.negSucc 25257275922793, Int.ofNat 15221410310623, Int.negSucc 3283905438045, Int.negSucc 5894237747779, Int.ofNat 9384326426118, Int.negSucc 7103631456821, Int.ofNat 1412566789624,
    Int.ofNat 4396841530839, Int.negSucc 7777919562125, Int.ofNat 7896556966100, Int.negSucc 5555202224348, Int.ofNat 2361098191304, Int.ofNat 245918773213, Int.negSucc 1579755856064, Int.ofNat 1736721936321,
    Int.negSucc 1241901095381, Int.ofNat 631431790722, Int.negSucc 207849605063, Int.ofNat 21136946139, Int.ofNat 15981992463, Int.negSucc 3887225922, Int.negSucc 4785362980, Int.ofNat 2490996710,
    Int.ofNat 1513017262, Int.negSucc 1710688220, Int.negSucc 272444802, Int.ofNat 1210651934, Int.negSucc 444793883, Int.negSucc 575660057, Int.ofNat 678216492, Int.negSucc 67519421,
    Int.negSucc 404911618, Int.ofNat 324766125, Int.ofNat 36786415, Int.negSucc 235107028, Int.ofNat 143707108, Int.ofNat 46258073, Int.negSucc 122835842, Int.ofNat 60060041,
    Int.ofNat 29075416, Int.negSucc 54116290, Int.ofNat 21063532, Int.ofNat 14120646, Int.negSucc 18189168, Int.ofNat 2823646, Int.ofNat 6177989, Int.negSucc 2351727,
    Int.negSucc 3079232, Int.ofNat 2897287, Int.ofNat 1423705, Int.negSucc 4696738, Int.ofNat 2539748, Int.ofNat 1965986, Int.negSucc 3959617, Int.ofNat 2046564,
    Int.ofNat 974614, Int.negSucc 2644831, Int.ofNat 2130538, Int.ofNat 213917, Int.negSucc 2017776, Int.ofNat 1678568, Int.negSucc 63272, Int.negSucc 1064844,
    Int.ofNat 1022552, Int.negSucc 386915, Int.negSucc 133878, Int.ofNat 317514, Int.negSucc 280185, Int.ofNat 173869, Int.negSucc 75242, Int.ofNat 8046,
    Int.ofNat 25431, Int.negSucc 32951, Int.ofNat 26569, Int.negSucc 16637, Int.ofNat 8633, Int.negSucc 3825, Int.ofNat 1473, Int.negSucc 498
],
  [
    Int.ofNat 10610103136342, Int.negSucc 18623719728252, Int.ofNat 11717135306164, Int.negSucc 2800532474260, Int.negSucc 5303507542807, Int.ofNat 10306521845488, Int.negSucc 11229895492620, Int.ofNat 8598798241154,
    Int.negSucc 4026504005126, Int.negSucc 567984069808, Int.ofNat 3728775269876, Int.negSucc 4893784337365, Int.ofNat 4366941151889, Int.negSucc 2944476914026, Int.ofNat 1445370376200, Int.negSucc 381921557571,
    Int.negSucc 123325325457, Int.ofNat 218981499058, Int.negSucc 134446558870, Int.ofNat 38101113003, Int.ofNat 6482550634, Int.negSucc 9041517509, Int.negSucc 203404037, Int.ofNat 3747841042,
    Int.negSucc 1198304285, Int.negSucc 1475320864, Int.ofNat 1305814452, Int.ofNat 306680484, Int.negSucc 1056450665, Int.ofNat 447456217, Int.ofNat 434368846, Int.negSucc 613677753,
    Int.ofNat 148386477, Int.ofNat 295325483, Int.negSucc 303342967, Int.ofNat 23864750, Int.ofNat 176031352, Int.negSucc 135624845, Int.negSucc 19842358, Int.ofNat 100814012,
    Int.negSucc 57608364, Int.negSucc 23763066, Int.ofNat 53135915, Int.negSucc 22545199, Int.negSucc 16794029, Int.ofNat 24882966, Int.negSucc 7232375, Int.negSucc 8445287,
    Int.ofNat 9814480, Int.negSucc 2627558, Int.negSucc 3041588, Int.ofNat 2326387, Int.negSucc 53399, Int.ofNat 141152, Int.negSucc 1394505, Int.ofNat 455325,
    Int.ofNat 2062512, Int.negSucc 2672072, Int.ofNat 150688, Int.ofNat 2969303, Int.negSucc 2766677, Int.negSucc 639464, Int.ofNat 3076998, Int.negSucc 1960176,
    Int.negSucc 934876, Int.ofNat 2395272, Int.negSucc 1507103, Int.negSucc 250702, Int.ofNat 1257776, Int.negSucc 1152060, Int.ofNat 508652, Int.ofNat 50666,
    Int.negSucc 293607, Int.ofNat 293188, Int.negSucc 198682, Int.ofNat 106756, Int.negSucc 48114, Int.ofNat 18706, Int.negSucc 6377, Int.ofNat 1927
],
  [
    Int.negSucc 22394539329827, Int.ofNat 38908565866895, Int.negSucc 23861005836046, Int.ofNat 6087940498755, Int.ofNat 7373221822892, Int.negSucc 12223586864198, Int.ofNat 8550998616277, Int.negSucc 107323210267,
    Int.negSucc 8094082608531, Int.ofNat 12352805067076, Int.negSucc 11675618340639, Int.ofNat 7529378184742, Int.negSucc 2468852068562, Int.negSucc 1367255407711, Int.ofNat 3090227964207, Int.negSucc 3011173254277,
    Int.ofNat 2031389422924, Int.negSucc 988272446852, Int.ofNat 309765839995, Int.negSucc 26724113593, Int.negSucc 23793490652, Int.ofNat 4161650599, Int.ofNat 7522471485, Int.negSucc 3178062491,
    Int.negSucc 2532137769, Int.ofNat 2374929529, Int.ofNat 499508035, Int.negSucc 1558328793, Int.ofNat 368181876, Int.ofNat 851288901, Int.negSucc 737314340, Int.negSucc 125925632,
    Int.ofNat 576738843, Int.negSucc 292636179, Int.negSucc 184815945, Int.ofNat 311938125, Int.negSucc 87626579, Int.negSucc 143669997, Int.ofNat 154153950, Int.negSucc 13624333,
    Int.negSucc 87303890, Int.ofNat 69649616, Int.ofNat 3457941, Int.negSucc 42531836, Int.ofNat 25397469, Int.ofNat 5858786, Int.negSucc 14408711, Int.ofNat 5063863,
    Int.ofNat 3791842, Int.negSucc 3170684, Int.negSucc 2807106, Int.ofNat 2887295, Int.ofNat 2896377, Int.negSucc 5577032, Int.ofNat 1264839, Int.ofNat 4461699,
    Int.negSucc 5518931, Int.ofNat 1037502, Int.ofNat 4791654, Int.negSucc 5442661, Int.ofNat 70693, Int.ofNat 4862323, Int.negSucc 4047177, Int.negSucc 589342,
    Int.ofNat 3602555, Int.negSucc 2747969, Int.ofNat 60833, Int.ofNat 1699844, Int.negSucc 1710812, Int.ofNat 796208, Int.ofNat 40430, Int.negSucc 404158,
    Int.ofNat 400884, Int.negSucc 262009, Int.ofNat 133040, Int.negSucc 55433, Int.ofNat 19379, Int.negSucc 5715, Int.ofNat 1407, Int.negSucc 278
]
]

private def st_HH_bxc4_p5 : List (List Int) := [
  [
    Int.negSucc 14753741485509, Int.ofNat 25829499711363, Int.negSucc 16128280698446, Int.ofNat 3832059689937, Int.ofNat 6972205081129, Int.negSucc 13165381393572, Int.ofNat 13679366010562, Int.negSucc 9610717888233,
    Int.ofNat 3430117863210, Int.ofNat 2235733467142, Int.negSucc 5643864655423, Int.ofNat 6375369916073, Int.negSucc 5115454962875, Int.ofNat 3034524152456, Int.negSucc 1156302881362, Int.ofNat 2165708035,
    Int.ofNat 416366333873, Int.negSucc 377164601962, Int.ofNat 190669570739, Int.negSucc 45772561326, Int.negSucc 10271952006, Int.ofNat 10502735015, Int.ofNat 1209597281, Int.negSucc 4556425637,
    Int.ofNat 1060549988, Int.ofNat 1822688274, Int.negSucc 1309278407, Int.negSucc 495015617, Int.ofNat 1095601433, Int.negSucc 298934350, Int.negSucc 556750316, Int.ofNat 568568180,
    Int.negSucc 10019541, Int.negSucc 368553593, Int.ofNat 251762109, Int.ofNat 76610837, Int.negSucc 223981149, Int.ofNat 104962936, Int.ofNat 80927277, Int.negSucc 133067811,
    Int.ofNat 48029765, Int.ofNat 50082112, Int.negSucc 71331164, Int.ofNat 24672654, Int.ofNat 21365656, Int.negSucc 27382207, Int.ofNat 10456967, Int.ofNat 3641862,
    Int.negSucc 5166612, Int.negSucc 280768, Int.negSucc 252703, Int.ofNat 6116360, Int.negSucc 5736053, Int.negSucc 2491142, Int.ofNat 8247344, Int.negSucc 6282563,
    Int.negSucc 682529, Int.ofNat 7371222, Int.negSucc 7302807, Int.negSucc 210790, Int.ofNat 7051035, Int.negSucc 5932714, Int.negSucc 717087, Int.ofNat 5109011,
    Int.negSucc 3873415, Int.ofNat 16013, Int.ofNat 2372102, Int.negSucc 2196983, Int.ofNat 824122, Int.ofNat 262273, Int.negSucc 603599, Int.ofNat 470999,
    Int.negSucc 234590, Int.ofNat 74079, Int.negSucc 5703, Int.negSucc 10555, Int.ofNat 8755, Int.negSucc 4484, Int.ofNat 1793, Int.negSucc 599
],
  [
    Int.ofNat 20186926270826, Int.negSucc 35103482420799, Int.ofNat 21624057831727, Int.negSucc 5721506097731, Int.negSucc 6294978331555, Int.ofNat 10592117462860, Int.negSucc 7283888519592, Int.negSucc 236524258824,
    Int.ofNat 7471043638311, Int.negSucc 11130838642643, Int.ofNat 10373357534173, Int.negSucc 6556977352314, Int.ofNat 1990986802727, Int.ofNat 1417625207602, Int.negSucc 2901179040689, Int.ofNat 2768994145193,
    Int.negSucc 1847620953316, Int.ofNat 891170176087, Int.negSucc 276715840764, Int.ofNat 23207520575, Int.ofNat 21074571102, Int.negSucc 3381956347, Int.negSucc 6745092512, Int.ofNat 2705036327,
    Int.ofNat 2308058122, Int.negSucc 2077123028, Int.negSucc 449257363, Int.ofNat 1317371578, Int.negSucc 269168988, Int.negSucc 720145171, Int.ofNat 547896687, Int.ofNat 189539982,
    Int.negSucc 496074450, Int.ofNat 177902794, Int.ofNat 231775904, Int.negSucc 281845787, Int.ofNat 37391375, Int.ofNat 165462474, Int.negSucc 142591939, Int.negSucc 4409978,
    Int.ofNat 90620959, Int.negSucc 60628802, Int.negSucc 11918987, Int.ofNat 40843281, Int.negSucc 16516155, Int.negSucc 11382560, Int.ofNat 12708352, Int.ofNat 1573763,
    Int.negSucc 9762697, Int.ofNat 2579471, Int.ofNat 9239668, Int.negSucc 9026303, Int.negSucc 2100715, Int.ofNat 8889004, Int.negSucc 6069220, Int.negSucc 675580,
    Int.ofNat 6067547, Int.negSucc 6114682, Int.ofNat 486665, Int.ofNat 5145346, Int.negSucc 5005418, Int.ofNat 232985, Int.ofNat 3446716, Int.negSucc 3122045,
    Int.ofNat 616205, Int.ofNat 1214114, Int.negSucc 1462139, Int.ofNat 856398, Int.negSucc 243272, Int.negSucc 84734, Int.ofNat 195594, Int.negSucc 205235,
    Int.ofNat 173725, Int.negSucc 126487, Int.ofNat 79611, Int.negSucc 43383, Int.ofNat 20569, Int.negSucc 8542, Int.ofNat 3128, Int.negSucc 1016
],
  [
    Int.ofNat 12646314327300, Int.negSucc 22093127754238, Int.ofNat 13691896167977, Int.negSucc 3149616817548, Int.negSucc 5937818017493, Int.ofNat 10913904246951, Int.negSucc 10995873503205, Int.ofNat 7298622395198,
    Int.negSucc 2054232640444, Int.negSucc 2496996168184, Int.ofNat 4986615403738, Int.negSucc 5221983899824, Int.ofNat 3912398568151, Int.negSucc 2091322596073, Int.ofNat 583922760528, Int.ofNat 250452230814,
    Int.negSucc 474683712206, Int.ofNat 359312157872, Int.negSucc 166155041783, Int.ofNat 36080634462, Int.ofNat 9515769951, Int.negSucc 8148076645, Int.negSucc 1483023901, Int.ofNat 3662351288,
    Int.negSucc 633628018, Int.negSucc 1517356240, Int.ofNat 951454427, Int.ofNat 444138738, Int.negSucc 799115766, Int.ofNat 137058040, Int.ofNat 457632507, Int.negSucc 378498673,
    Int.negSucc 70985954, Int.ofNat 310428794, Int.negSucc 161280997, Int.negSucc 105475171, Int.ofNat 192097718, Int.negSucc 69109675, Int.negSucc 82628634, Int.ofNat 110601065,
    Int.negSucc 31657240, Int.negSucc 46459392, Int.ofNat 55844531, Int.negSucc 13052050, Int.negSucc 21991845, Int.ofNat 20965472, Int.negSucc 2624089, Int.negSucc 8844254,
    Int.ofNat 5656285, Int.ofNat 3935246, Int.negSucc 5072523, Int.negSucc 2353156, Int.ofNat 5402034, Int.negSucc 1754024, Int.negSucc 1940850, Int.ofNat 3692922,
    Int.negSucc 3102900, Int.negSucc 502220, Int.ofNat 4065843, Int.negSucc 3277622, Int.negSucc 754389, Int.ofNat 3053125, Int.negSucc 1867668, Int.negSucc 257345,
    Int.ofNat 978470, Int.negSucc 528170, Int.ofNat 134266, Int.negSucc 199705, Int.ofNat 352582, Int.negSucc 282790, Int.ofNat 49608, Int.ofNat 150242,
    Int.negSucc 220497, Int.ofNat 188717, Int.negSucc 121718, Int.ofNat 64047, Int.negSucc 28549, Int.ofNat 11017, Int.negSucc 3731, Int.ofNat 1120
],
  [
    Int.negSucc 13950149700983, Int.ofNat 24190210154949, Int.negSucc 14731194715557, Int.ofNat 3657829897939, Int.ofNat 4557123528569, Int.negSucc 7260441306228, Int.ofNat 4646678485882, Int.ofNat 772051281588,
    Int.negSucc 5769119003494, Int.ofNat 8068837595517, Int.negSucc 7195154293918, Int.ofNat 4235339267269, Int.negSucc 896448295932, Int.negSucc 1474877727342, Int.ofNat 2394369667586, Int.negSucc 2154105910909,
    Int.ofNat 1390131797956, Int.negSucc 651836507473, Int.ofNat 195111362737, Int.negSucc 13531278644, Int.negSucc 15301379126, Int.ofNat 1694445278, Int.ofNat 5044856717, Int.negSucc 1686196860,
    Int.negSucc 1851490865, Int.ofNat 1466562531, Int.ofNat 397455464, Int.negSucc 937813692, Int.ofNat 144690460, Int.ofNat 513656421, Int.negSucc 331107231, Int.negSucc 187706766,
    Int.ofNat 348140767, Int.negSucc 79931994, Int.negSucc 201974281, Int.ofNat 200035673, Int.negSucc 3585133, Int.negSucc 133592556, Int.ofNat 98781056, Int.ofNat 13976022,
    Int.negSucc 68857609, Int.ofNat 37529223, Int.ofNat 16157826, Int.negSucc 31235423, Int.ofNat 7751034, Int.ofNat 14457791, Int.negSucc 12977092, Int.negSucc 1645276,
    Int.ofNat 10608201, Int.negSucc 6201750, Int.negSucc 3562755, Int.ofNat 6302708, Int.negSucc 2343739, Int.negSucc 837788, Int.ofNat 1885189, Int.negSucc 2418965,
    Int.ofNat 1808939, Int.ofNat 645796, Int.negSucc 2700549, Int.ofNat 2129849, Int.ofNat 128125, Int.negSucc 1792612, Int.ofNat 1857595, Int.negSucc 800589,
    Int.negSucc 446933, Int.ofNat 1169859, Int.negSucc 1122609, Int.ofNat 555207, Int.ofNat 54619, Int.negSucc 378941, Int.ofNat 392516, Int.negSucc 250964,
    Int.ofNat 105312, Int.negSucc 19142, Int.negSucc 12303, Int.ofNat 15281, Int.negSucc 9863, Int.ofNat 4804, Int.negSucc 1931, Int.ofNat 665
],
  [
    Int.negSucc 11558075808049, Int.ofNat 20308210068103, Int.negSucc 12929416281445, Int.ofNat 3652109472741, Int.ofNat 4381619120396, Int.negSucc 8845927007963, Int.ofNat 9047427660625, Int.negSucc 5948220222481,
    Int.ofNat 1487023275193, Int.ofNat 2387327980626, Int.negSucc 4483724165026, Int.ofNat 4634383513631, Int.negSucc 3456210740606, Int.ofNat 1847021678089, Int.negSucc 521748797410, Int.negSucc 210948072598,
    Int.ofNat 409365515328, Int.negSucc 311023931235, Int.ofNat 144364619639, Int.negSucc 31879641621, Int.negSucc 7802362390, Int.ofNat 6962652650, Int.ofNat 1162145806, Int.negSucc 3071558584,
    Int.ofNat 583940872, Int.ofNat 1219049248, Int.negSucc 798426109, Int.negSucc 308222615, Int.ofNat 594934773, Int.negSucc 92569926, Int.negSucc 343880684, Int.ofNat 262518719,
    Int.ofNat 77672111, Int.negSucc 235705636, Int.ofNat 103971918, Int.ofNat 93665989, Int.negSucc 139654303, Int.ofNat 35781836, Int.ofNat 70546604, Int.negSucc 76380400,
    Int.ofNat 9319703, Int.ofNat 43485246, Int.negSucc 38587649, Int.ofNat 716181, Int.ofNat 23837302, Int.negSucc 18102197, Int.negSucc 579639, Int.ofNat 10898276,
    Int.negSucc 7853716, Int.ofNat 385239, Int.ofNat 2444258, Int.negSucc 2114049, Int.ofNat 2488268, Int.negSucc 2120733, Int.negSucc 408542, Int.ofNat 3269356,
    Int.negSucc 3492034, Int.ofNat 575041, Int.ofNat 2997327, Int.negSucc 3986129, Int.ofNat 1269200, Int.ofNat 2624274, Int.negSucc 3928833, Int.ofNat 1706401,
    Int.ofNat 1491901, Int.negSucc 2816488, Int.ofNat 1833443, Int.negSucc 76070, Int.negSucc 986739, Int.ofNat 1038971, Int.negSucc 569522, Int.ofNat 111314,
    Int.ofNat 119839, Int.negSucc 160404, Int.ofNat 117538, Int.negSucc 65163, Int.ofNat 29766, Int.negSucc 11629, Int.ofNat 3965, Int.negSucc 1195
],
  [
    Int.ofNat 14637626728375, Int.negSucc 25576404282899, Int.ofNat 16071970899047, Int.negSucc 4727667626103, Int.negSucc 4088363846028, Int.ofNat 7640310898225, Int.negSucc 5855835994777, Int.ofNat 929079968067,
    Int.ofNat 4105863207716, Int.negSucc 6934920665469, Int.ofNat 6840585532185, Int.negSucc 4600090429452, Int.ofNat 1694047247466, Int.ofNat 590517217637, Int.negSucc 1679017231638, Int.ofNat 1707819633647,
    Int.negSucc 1181517151309, Int.ofNat 589140123558, Int.negSucc 192047350274, Int.ofNat 20486821674, Int.ofNat 13565243999, Int.negSucc 3374379645, Int.negSucc 3999622247, Int.ofNat 2106615567,
    Int.ofNat 1184516104, Int.negSucc 1413521519, Int.negSucc 45165428, Int.ofNat 731397531, Int.negSucc 252864772, Int.negSucc 321728825, Int.ofNat 290776592, Int.ofNat 78794777,
    Int.negSucc 241664194, Int.ofNat 77405355, Int.ofNat 129964420, Int.negSucc 139303489, Int.negSucc 1887380, Int.ofNat 102436684, Int.negSucc 71614568, Int.negSucc 20046088,
    Int.ofNat 63199627, Int.negSucc 32845493, Int.negSucc 16480413, Int.ofNat 32319561, Int.negSucc 13060793, Int.negSucc 9162193, Int.ofNat 12760595, Int.negSucc 3429040,
    Int.negSucc 3060719, Int.ofNat 1401319, Int.ofNat 753856, Int.ofNat 1336788, Int.negSucc 3572883, Int.ofNat 2059644, Int.ofNat 2217732, Int.negSucc 5014635,
    Int.ofNat 3317590, Int.ofNat 1847670, Int.negSucc 5732595, Int.ofNat 4025773, Int.ofNat 1796046, Int.negSucc 5606197, Int.ofNat 3806198, Int.ofNat 971630,
    Int.negSucc 3840408, Int.ofNat 3044995, Int.negSucc 497870, Int.negSucc 1311749, Int.ofNat 1563244, Int.negSucc 893454, Int.ofNat 171565, Int.ofNat 204837,
    Int.negSucc 270164, Int.ofNat 196393, Int.negSucc 107471, Int.ofNat 48110, Int.negSucc 18259, Int.ofNat 5984, Int.negSucc 1710, Int.ofNat 427
],
  [
    Int.ofNat 2632946662033, Int.negSucc 4622553574086, Int.ofNat 2876622149185, Int.negSucc 526161923463, Int.negSucc 1766874282992, Int.ofNat 3383236560674, Int.negSucc 3944621113767, Int.ofNat 3429585897473,
    Int.negSucc 2156533236915, Int.ofNat 637837533334, Int.ofNat 629996527656, Int.negSucc 1344434856792, Int.ofNat 1467537592719, Int.negSucc 1173354685817, Int.ofNat 719408826205, Int.negSucc 318870296023,
    Int.ofNat 72751780948, Int.ofNat 24247498209, Int.negSucc 32445432283, Int.ofNat 12959769125, Int.ofNat 855171160, Int.negSucc 3081103301, Int.ofNat 386446653, Int.ofNat 1198555214,
    Int.negSucc 643447743, Int.negSucc 321740719, Int.ofNat 462987700, Int.negSucc 17418529, Int.negSucc 265624741, Int.ofNat 134044608, Int.ofNat 106701382, Int.negSucc 143632221,
    Int.negSucc 710975, Int.ofNat 108769164, Int.negSucc 63764524, Int.negSucc 48689344, Int.ofNat 90456274, Int.negSucc 32507223, Int.negSucc 46924561, Int.ofNat 65492000,
    Int.negSucc 21379653, Int.negSucc 26812090, Int.ofNat 37250237, Int.negSucc 14667235, Int.negSucc 9872691, Int.ofNat 14756310, Int.negSucc 6182988, Int.negSucc 296363,
    Int.ofNat 717274, Int.negSucc 488204, Int.ofNat 2601574, Int.negSucc 4729482, Int.ofNat 3433074, Int.ofNat 1814701, Int.negSucc 6266631, Int.ofNat 5503085,
    Int.ofNat 86330, Int.negSucc 6059089, Int.ofNat 6773667, Int.negSucc 902441, Int.negSucc 5796906, Int.ofNat 6503372, Int.negSucc 1260946, Int.negSucc 3954317,
    Int.ofNat 4695067, Int.negSucc 1844637, Int.negSucc 1129405, Int.ofNat 2163550, Int.negSucc 1544552, Int.ofNat 489598, Int.ofNat 199105, Int.negSucc 402643,
    Int.ofNat 332802, Int.negSucc 197988, Int.ofNat 94907, Int.negSucc 38346, Int.ofNat 13364, Int.negSucc 4071, Int.ofNat 1092, Int.negSucc 259
],
  [
    Int.negSucc 10318755098260, Int.ofNat 18057553813130, Int.negSucc 11386251870827, Int.ofNat 3301321448428, Int.ofNat 3201169920036, Int.negSucc 6159035766586, Int.ofNat 5365671804515, Int.negSucc 2168274883015,
    Int.negSucc 1427044527287, Int.ofNat 3782246125344, Int.negSucc 4253064116864, Int.ofNat 3194555766843, Int.negSucc 1498430225880, Int.ofNat 19057503667, Int.ofNat 794766396662, Int.negSucc 946561231394,
    Int.ofNat 706715111364, Int.negSucc 375031404289, Int.ofNat 132266488313, Int.negSucc 18468080063, Int.negSucc 8388073424, Int.ofNat 3357734160, Int.ofNat 2141363317, Int.negSucc 1706415126,
    Int.negSucc 425300244, Int.ofNat 938561952, Int.negSucc 154176787, Int.negSucc 413941889, Int.ofNat 259123503, Int.ofNat 106164087, Int.negSucc 179564022, Int.ofNat 5872829,
    Int.ofNat 112520731, Int.negSucc 49574333, Int.negSucc 69283133, Int.ofNat 88924919, Int.negSucc 10175354, Int.negSucc 62825675, Int.ofNat 60189791, Int.negSucc 4701105,
    Int.negSucc 34830104, Int.ofNat 29900376, Int.negSucc 4156802, Int.negSucc 12178126, Int.ofNat 9162315, Int.ofNat 128861, Int.negSucc 795386, Int.negSucc 3573564,
    Int.ofNat 2698410, Int.ofNat 2542691, Int.negSucc 6309764, Int.ofNat 5723416, Int.ofNat 473257, Int.negSucc 6990129, Int.ofNat 7013008, Int.negSucc 1025011,
    Int.negSucc 5335455, Int.ofNat 7062139, Int.negSucc 2757312, Int.negSucc 3926378, Int.ofNat 6760390, Int.negSucc 3414406, Int.negSucc 2172127, Int.ofNat 4788514,
    Int.negSucc 3255223, Int.ofNat 141796, Int.ofNat 1839700, Int.negSucc 1985684, Int.ofNat 1112982, Int.negSucc 205288, Int.negSucc 290413, Int.ofNat 401325,
    Int.negSucc 318806, Int.ofNat 196058, Int.negSucc 101269, Int.ofNat 45523, Int.negSucc 18146, Int.ofNat 6483, Int.negSucc 2090, Int.ofNat 610
]
]

private def st_HH_bxc4_p6 : List (List Int) := [
  [
    Int.ofNat 4099875910684, Int.negSucc 7218578478250, Int.ofNat 4703494277580, Int.negSucc 1717186298343, Int.negSucc 582290634889, Int.ofNat 1491030243833, Int.negSucc 1025837927837, Int.negSucc 202144672493,
    Int.ofNat 1386889028148, Int.negSucc 1947140662759, Int.ofNat 1744786344113, Int.negSucc 1032407874867, Int.ofNat 222396151246, Int.ofNat 355883016662, Int.negSucc 582075766367, Int.ofNat 525695272879,
    Int.negSucc 340961967487, Int.ofNat 161517907910, Int.negSucc 49805475168, Int.ofNat 4619457391, Int.ofNat 3347301793, Int.negSucc 573529758, Int.negSucc 1001383658, Int.ofNat 361337883,
    Int.ofNat 358853153, Int.negSucc 276195993, Int.negSucc 89258652, Int.ofNat 180935929, Int.negSucc 25552770, Int.negSucc 83402054, Int.ofNat 44559315, Int.ofNat 25371378,
    Int.negSucc 22983259, Int.negSucc 26214629, Int.ofNat 36830773, Int.ofNat 5898993, Int.negSucc 44895262, Int.ofNat 36965696, Int.ofNat 6279187, Int.negSucc 35369894,
    Int.ofNat 25524600, Int.ofNat 998548, Int.negSucc 16786505, Int.ofNat 12458021, Int.ofNat 1150074, Int.negSucc 5275080, Int.negSucc 110768, Int.ofNat 2332141,
    Int.negSucc 33507, Int.negSucc 3247694, Int.ofNat 5415120, Int.negSucc 1309693, Int.negSucc 5879580, Int.ofNat 7144294, Int.negSucc 1674017, Int.negSucc 4610980,
    Int.ofNat 7003928, Int.negSucc 3666341, Int.negSucc 3145345, Int.ofNat 7090408, Int.negSucc 4310016, Int.negSucc 1760374, Int.ofNat 5017150, Int.negSucc 3607331,
    Int.ofNat 304688, Int.ofNat 1791700, Int.negSucc 1932571, Int.ofNat 1066406, Int.negSucc 217774, Int.negSucc 222162, Int.ofNat 323049, Int.negSucc 266299,
    Int.ofNat 175133, Int.negSucc 100033, Int.ofNat 51070, Int.negSucc 23500, Int.ofNat 9758, Int.negSucc 3654, Int.ofNat 1233, Int.negSucc 375
],
  [
    Int.ofNat 2422732243463, Int.negSucc 4162276335610, Int.ofNat 2406747754624, Int.negSucc 310611479438, Int.negSucc 1321482016558, Int.ofNat 1986375685919, Int.negSucc 1669124634909, Int.ofNat 766517989303,
    Int.ofNat 175206197694, Int.negSucc 741987336243, Int.ofNat 805513394179, Int.negSucc 499975909987, Int.ofNat 78846391507, Int.ofNat 241952156484, Int.negSucc 370624162521, Int.ofNat 334846602316,
    Int.negSucc 220635654896, Int.ofNat 107495278773, Int.negSucc 34891236083, Int.ofNat 3991613426, Int.ofNat 2318699304, Int.negSucc 695392100, Int.negSucc 610502977, Int.ofNat 368154143,
    Int.ofNat 174111512, Int.negSucc 244600115, Int.ofNat 18742165, Int.ofNat 116077917, Int.negSucc 69013238, Int.negSucc 18552833, Int.ofNat 27517442, Int.ofNat 14051576,
    Int.negSucc 32428373, Int.ofNat 4515007, Int.ofNat 34444962, Int.negSucc 38058789, Int.ofNat 10618617, Int.ofNat 18600893, Int.negSucc 27846913, Int.ofNat 13132796,
    Int.ofNat 3484880, Int.negSucc 9511515, Int.ofNat 8590137, Int.negSucc 2370791, Int.negSucc 773553, Int.negSucc 1261125, Int.negSucc 516143, Int.ofNat 3279323,
    Int.negSucc 3107136, Int.ofNat 4076790, Int.negSucc 2036607, Int.negSucc 5050398, Int.ofNat 7888436, Int.negSucc 3125305, Int.negSucc 3029925, Int.ofNat 6754477,
    Int.negSucc 6436016, Int.ofNat 237568, Int.ofNat 7515708, Int.negSucc 8233895, Int.ofNat 893663, Int.ofNat 6212835, Int.negSucc 6440396, Int.ofNat 1574774,
    Int.ofNat 2639682, Int.negSucc 3312429, Int.ofNat 1615852, Int.ofNat 142987, Int.negSucc 856877, Int.ofNat 722363, Int.negSucc 329450, Int.ofNat 42554,
    Int.ofNat 70856, Int.negSucc 78219, Int.ofNat 51328, Int.negSucc 26068, Int.ofNat 11055, Int.negSucc 4050, Int.ofNat 1306, Int.negSucc 375
],
  [
    Int.negSucc 3141177239023, Int.ofNat 5431227632718, Int.negSucc 3255399414013, Int.ofNat 687953108625, Int.ofNat 1263239754052, Int.negSucc 1999598037436, Int.ofNat 1556576901749, Int.negSucc 477843006073,
    Int.negSucc 544176272247, Int.ofNat 1031007158165, Int.negSucc 892085170847, Int.ofNat 360588769124, Int.ofNat 215727782465, Int.negSucc 579064433574, Int.ofNat 655231323986, Int.negSucc 522799402944,
    Int.ofNat 317021211103, Int.negSucc 143355089360, Int.ofNat 42505290005, Int.negSucc 3681780969, Int.negSucc 2784099473, Int.ofNat 464166609, Int.ofNat 772911667, Int.negSucc 260794398,
    Int.negSucc 281891881, Int.ofNat 205714592, Int.ofNat 71683714, Int.negSucc 144543475, Int.ofNat 37811003, Int.ofNat 40686554, Int.negSucc 21557581, Int.negSucc 16725983,
    Int.ofNat 11840452, Int.ofNat 21918768, Int.negSucc 32125531, Int.ofNat 8542447, Int.ofNat 15605572, Int.negSucc 19779412, Int.ofNat 5976922, Int.ofNat 5220201,
    Int.negSucc 2170230, Int.negSucc 2205560, Int.ofNat 1181241, Int.ofNat 3370028, Int.negSucc 8376247, Int.ofNat 5045103, Int.ofNat 3880160, Int.negSucc 7298828,
    Int.ofNat 6601746, Int.negSucc 3415813, Int.negSucc 4518400, Int.ofNat 9473980, Int.negSucc 5640262, Int.negSucc 1268465, Int.ofNat 6072904, Int.negSucc 8048953,
    Int.ofNat 4336604, Int.ofNat 4883912, Int.negSucc 10706670, Int.ofNat 5985341, Int.ofNat 4145840, Int.negSucc 9016783, Int.ofNat 5298033, Int.ofNat 1402577,
    Int.negSucc 4753492, Int.ofNat 3592284, Int.negSucc 687283, Int.negSucc 1257085, Int.ofNat 1550528, Int.negSucc 913245, Int.ofNat 207490, Int.ofNat 178615,
    Int.negSucc 264555, Int.ofNat 205224, Int.negSucc 120048, Int.ofNat 57988, Int.negSucc 24045, Int.ofNat 8739, Int.negSucc 2820, Int.ofNat 814
],
  [
    Int.ofNat 1066046358441, Int.negSucc 1838087067991, Int.ofNat 1085552012396, Int.negSucc 193934675264, Int.negSucc 492992688855, Int.ofNat 772388927206, Int.negSucc 656698234552, Int.ofNat 327582734191,
    Int.negSucc 12341684625, Int.negSucc 136875067843, Int.ofNat 96858680953, Int.ofNat 53126373424, Int.negSucc 203113671270, Int.ofNat 278130252455, Int.negSucc 264172889403, Int.ofNat 193452579053,
    Int.negSucc 111103808267, Int.ofNat 48345803113, Int.negSucc 14026452110, Int.ofNat 1351124907, Int.ofNat 764320931, Int.negSucc 149667528, Int.negSucc 181923883, Int.ofNat 60456336,
    Int.ofNat 50978226, Int.negSucc 21972683, Int.negSucc 32688221, Int.ofNat 33097142, Int.negSucc 3400599, Int.negSucc 9224028, Int.ofNat 6942503, Int.negSucc 5249019,
    Int.ofNat 9160137, Int.negSucc 9775416, Int.negSucc 12161, Int.ofNat 7096548, Int.negSucc 6374473, Int.ofNat 1200356, Int.ofNat 2795573, Int.ofNat 1525770,
    Int.negSucc 5179683, Int.ofNat 1857662, Int.ofNat 3307297, Int.negSucc 8270889, Int.ofNat 6841629, Int.ofNat 2120669, Int.negSucc 7528681, Int.ofNat 7501975,
    Int.negSucc 4413375, Int.negSucc 3657576, Int.ofNat 9836473, Int.negSucc 6961898, Int.negSucc 399286, Int.ofNat 5732346, Int.negSucc 8122747, Int.ofNat 5625805,
    Int.ofNat 2895647, Int.negSucc 10348161, Int.ofNat 8131074, Int.ofNat 1698918, Int.negSucc 8807140, Int.ofNat 7225125, Int.negSucc 503840, Int.negSucc 4447160,
    Int.ofNat 4618832, Int.negSucc 1820892, Int.negSucc 832333, Int.ofNat 1804858, Int.negSucc 1392631, Int.ofNat 549626, Int.ofNat 68219, Int.negSucc 308844,
    Int.ofNat 299060, Int.negSucc 201041, Int.ofNat 108715, Int.negSucc 49881, Int.ofNat 19937, Int.negSucc 7049, Int.ofNat 2226, Int.negSucc 632
],
  [
    Int.ofNat 461137100968, Int.negSucc 791240883991, Int.ofNat 464394156804, Int.negSucc 102476069140, Int.negSucc 129621049433, Int.ofNat 150357612303, Int.ofNat 4454556399, Int.negSucc 215703359947,
    Int.ofNat 355766247717, Int.negSucc 356063333477, Int.ofNat 230850450324, Int.negSucc 52308432862, Int.negSucc 98983364358, Int.ofNat 175394051029, Int.negSucc 175206874016, Int.ofNat 128450642466,
    Int.negSucc 71711232068, Int.ofNat 29053952493, Int.negSucc 6879566614, Int.negSucc 240722167, Int.ofNat 645743144, Int.ofNat 106220859, Int.negSucc 229993168, Int.negSucc 14288006,
    Int.ofNat 128055320, Int.negSucc 47989162, Int.negSucc 40481651, Int.ofNat 41555936, Int.ofNat 1400734, Int.negSucc 16571156, Int.negSucc 2708097, Int.ofNat 17237638,
    Int.negSucc 10618324, Int.negSucc 6625820, Int.ofNat 12505846, Int.negSucc 4668127, Int.negSucc 1246083, Int.ofNat 847752, Int.ofNat 3761159, Int.negSucc 4301575,
    Int.negSucc 3240188, Int.ofNat 8710701, Int.negSucc 7944381, Int.ofNat 2576259, Int.ofNat 5714090, Int.negSucc 9065366, Int.ofNat 5946683, Int.negSucc 1682374,
    Int.negSucc 3892466, Int.ofNat 8586963, Int.negSucc 6456854, Int.negSucc 398863, Int.ofNat 5530163, Int.negSucc 7643531, Int.ofNat 5866747, Int.ofNat 1716403,
    Int.negSucc 9926986, Int.ofNat 9356034, Int.ofNat 284909, Int.negSucc 8774085, Int.ofNat 8284689, Int.negSucc 1394866, Int.negSucc 4317686, Int.ofNat 4951197,
    Int.negSucc 2157451, Int.negSucc 655755, Int.ofNat 1740214, Int.negSucc 1375949, Int.ofNat 560453, Int.ofNat 35765, Int.negSucc 267150, Int.ofNat 262211,
    Int.negSucc 176124, Int.ofNat 95200, Int.negSucc 43863, Int.ofNat 17725, Int.negSucc 6387, Int.ofNat 2074, Int.negSucc 611, Int.ofNat 164
],
  [
    Int.negSucc 817352336219, Int.ofNat 1392455055926, Int.negSucc 783413884632, Int.ofNat 93836958552, Int.ofNat 380295546226, Int.negSucc 486854137357, Int.ofNat 277382361690, Int.ofNat 51436066345,
    Int.negSucc 285975085914, Int.ofNat 310175220267, Int.negSucc 144439178801, Int.negSucc 97466655010, Int.ofNat 290859180212, Int.negSucc 366427157976, Int.ofNat 328218838132, Int.negSucc 227872793433,
    Int.ofNat 123222074539, Int.negSucc 49175042033, Int.ofNat 11916488343, Int.negSucc 36467828, Int.negSucc 895203643, Int.negSucc 116293664, Int.ofNat 289683700, Int.ofNat 22606677,
    Int.negSucc 147758320, Int.ofNat 38097429, Int.ofNat 61570535, Int.negSucc 46430443, Int.negSucc 9037233, Int.ofNat 20666914, Int.ofNat 2912797, Int.negSucc 16841947,
    Int.ofNat 5975756, Int.ofNat 9905726, Int.negSucc 10511427, Int.ofNat 3079218, Int.ofNat 230735, Int.ofNat 1866507, Int.negSucc 2959366, Int.negSucc 3570412,
    Int.ofNat 10411776, Int.negSucc 8723619, Int.ofNat 672764, Int.ofNat 8314492, Int.negSucc 11009903, Int.ofNat 5279770, Int.ofNat 1461831, Int.negSucc 5661774,
    Int.ofNat 7692525, Int.negSucc 5346947, Int.negSucc 237388, Int.ofNat 5008283, Int.negSucc 7338126, Int.ofNat 6386289, Int.ofNat 10535, Int.negSucc 8944730,
    Int.ofNat 11143449, Int.negSucc 2610024, Int.negSucc 8283638, Int.ofNat 10616287, Int.negSucc 3640354, Int.negSucc 4302522, Int.ofNat 6425920, Int.negSucc 3257987,
    Int.negSucc 670235, Int.ofNat 2311764, Int.negSucc 1761612, Int.ofNat 546770, Int.ofNat 245281, Int.negSucc 436088, Int.ofNat 308378, Int.negSucc 136182,
    Int.ofNat 30843, Int.ofNat 8378, Int.negSucc 13708, Int.ofNat 9049, Int.negSucc 4376, Int.ofNat 1735, Int.negSucc 589, Int.ofNat 175
],
  [
    Int.ofNat 520631239876, Int.negSucc 866113989165, Int.ofNat 426103428909, Int.ofNat 71606809320, Int.negSucc 414385903667, Int.ofNat 495212140183, Int.negSucc 353760575224, Int.ofNat 131057102012,
    Int.ofNat 24415027956, Int.negSucc 37335458437, Int.negSucc 70928894209, Int.ofNat 217473463013, Int.negSucc 318167811435, Int.ofNat 332540128985, Int.negSucc 272114393659, Int.ofNat 178361157988,
    Int.negSucc 92293987181, Int.ofNat 35424447942, Int.negSucc 8254897921, Int.ofNat 27964671, Int.ofNat 546621764, Int.ofNat 94806046, Int.negSucc 164076610, Int.negSucc 33370369,
    Int.ofNat 84981975, Int.negSucc 5800307, Int.negSucc 45249817, Int.ofNat 23659707, Int.ofNat 8348369, Int.negSucc 9168965, Int.negSucc 5430031, Int.ofNat 8698449,
    Int.ofNat 2547298, Int.negSucc 10369250, Int.ofNat 8195517, Int.negSucc 2623704, Int.negSucc 923833, Int.ofNat 1764615, Int.negSucc 4963847, Int.ofNat 8692575,
    Int.negSucc 6581819, Int.negSucc 605072, Int.ofNat 8532248, Int.negSucc 10988382, Int.ofNat 5366605, Int.ofNat 2107845, Int.negSucc 6668216, Int.ofNat 7777630,
    Int.negSucc 5122144, Int.ofNat 252586, Int.ofNat 4520419, Int.negSucc 7579262, Int.ofNat 7210444, Int.negSucc 1227696, Int.negSucc 8097789, Int.ofNat 12251406,
    Int.negSucc 5368415, Int.negSucc 6829890, Int.ofNat 12337195, Int.negSucc 6613007, Int.negSucc 3245734, Int.ofNat 7872339, Int.negSucc 5193798, Int.negSucc 60202,
    Int.ofNat 3010900, Int.negSucc 2679623, Int.ofNat 909715, Int.ofNat 435268, Int.negSucc 797049, Int.ofNat 548737, Int.negSucc 194655, Int.negSucc 20858,
    Int.ofNat 87038, Int.negSucc 75622, Int.ofNat 45521, Int.negSucc 22019, Int.ofNat 9030, Int.negSucc 3224, Int.ofNat 1017, Int.negSucc 286
],
  [
    Int.ofNat 67166060914, Int.negSucc 139564239974, Int.ofNat 153315433981, Int.negSucc 171048802285, Int.ofNat 188403518200, Int.negSucc 203060879653, Int.ofNat 214273679207, Int.negSucc 220820884989,
    Int.ofNat 219640059183, Int.negSucc 206769813788, Int.ofNat 180147660863, Int.negSucc 142037911270, Int.ofNat 99033316275, Int.negSucc 59377826209, Int.ofNat 29368643733, Int.negSucc 11088951979,
    Int.ofNat 2618969505, Int.negSucc 79591066, Int.negSucc 83781158, Int.negSucc 109878107, Int.ofNat 89978984, Int.ofNat 18094300, Int.negSucc 48800930, Int.ofNat 5568006,
    Int.ofNat 29080987, Int.negSucc 22387637, Int.ofNat 669689, Int.ofNat 5801135, Int.ofNat 2709820, Int.negSucc 6998259, Int.ofNat 865639, Int.ofNat 8166531,
    Int.negSucc 10399249, Int.ofNat 5649822, Int.negSucc 1063321, Int.negSucc 1591957, Int.ofNat 3547248, Int.negSucc 6114478, Int.ofNat 7761006, Int.negSucc 4274667,
    Int.negSucc 2629470, Int.ofNat 7966987, Int.negSucc 8636821, Int.ofNat 3913558, Int.ofNat 2167578, Int.negSucc 5669427, Int.ofNat 6723018, Int.negSucc 5131812,
    Int.ofNat 740249, Int.ofNat 4597719, Int.negSucc 8385671, Int.ofNat 7772419, Int.negSucc 1159596, Int.negSucc 8413635, Int.ofNat 12792899, Int.negSucc 6238714,
    Int.negSucc 6309964, Int.ofNat 12967890, Int.negSucc 7988578, Int.negSucc 2431415, Int.ofNat 8278157, Int.negSucc 6218557, Int.ofNat 601097, Int.ofNat 3072052,
    Int.negSucc 3126000, Int.ofNat 1268233, Int.ofNat 355092, Int.negSucc 907501, Int.ofNat 689386, Int.negSucc 274946, Int.negSucc 7251, Int.ofNat 108960,
    Int.negSucc 104202, Int.ofNat 67115, Int.negSucc 34557, Int.ofNat 15087, Int.negSucc 5746, Int.ofNat 1941, Int.negSucc 587, Int.ofNat 160
]
]

private def st_HH_bxc4_p7 : List (List Int) := [
  [
    Int.negSucc 206375347308, Int.ofNat 357744327328, Int.negSucc 221131936590, Int.ofNat 71246388355, Int.ofNat 23464259236, Int.negSucc 31996643977, Int.negSucc 26355331061, Int.ofNat 99300217051,
    Int.negSucc 135312862983, Int.ofNat 111819937703, Int.negSucc 42294826419, Int.negSucc 37984275038, Int.ofNat 95037970830, Int.negSucc 113080541075, Int.ofNat 97339142084, Int.negSucc 65150034197,
    Int.ofNat 33779636911, Int.negSucc 12670662439, Int.ofNat 2660038111, Int.ofNat 188861094, Int.negSucc 223457459, Int.negSucc 75310071, Int.ofNat 75749595, Int.ofNat 31556374,
    Int.negSucc 54084316, Int.ofNat 8791843, Int.ofNat 21085325, Int.negSucc 11616269, Int.negSucc 4143855, Int.ofNat 2622826, Int.ofNat 8227013, Int.negSucc 11886861,
    Int.ofNat 4427209, Int.ofNat 3747812, Int.negSucc 6677767, Int.ofNat 6102247, Int.negSucc 5106768, Int.ofNat 4531774, Int.negSucc 914373, Int.negSucc 4923298,
    Int.ofNat 8478753, Int.negSucc 7521743, Int.ofNat 2076837, Int.ofNat 3861457, Int.negSucc 6648896, Int.ofNat 6846045, Int.negSucc 4438957, Int.negSucc 282648,
    Int.ofNat 5629114, Int.negSucc 9310554, Int.ofNat 7699648, Int.ofNat 22538, Int.negSucc 9538097, Int.ofNat 13066830, Int.negSucc 6024526, Int.negSucc 6642660,
    Int.ofNat 13528955, Int.negSucc 8602157, Int.negSucc 2301257, Int.ofNat 8725111, Int.negSucc 6740147, Int.ofNat 779146, Int.ofNat 3177349, Int.negSucc 3254586,
    Int.ofNat 1313423, Int.ofNat 336557, Int.negSucc 858917, Int.ofNat 624782, Int.negSucc 234830, Int.negSucc 7120, Int.ofNat 82017, Int.negSucc 71585,
    Int.ofNat 41798, Int.negSucc 19384, Int.ofNat 7600, Int.negSucc 2609, Int.ofNat 804, Int.negSucc 228, Int.ofNat 60, Int.negSucc 15
],
  [
    Int.negSucc 807534286, Int.ofNat 3676837633, Int.negSucc 8343076163, Int.ofNat 12343449157, Int.negSucc 13457469511, Int.ofNat 12514238768, Int.negSucc 12918004822, Int.ofNat 18004763194,
    Int.negSucc 28254420483, Int.ofNat 40466344122, Int.negSucc 49498905826, Int.ofNat 51283956552, Int.negSucc 45049628580, Int.ofNat 33415209266, Int.negSucc 20611419775, Int.ofNat 10203290826,
    Int.negSucc 3733710862, Int.ofNat 779800680, Int.ofNat 49940165, Int.negSucc 66715544, Int.negSucc 13474147, Int.ofNat 12923003, Int.ofNat 14624526, Int.negSucc 15741732,
    Int.negSucc 1196086, Int.ofNat 11429554, Int.negSucc 8927870, Int.ofNat 4417091, Int.negSucc 5129141, Int.ofNat 6963265, Int.negSucc 5092740, Int.negSucc 971858,
    Int.ofNat 6471371, Int.negSucc 8375675, Int.ofNat 7678886, Int.negSucc 5196794, Int.ofNat 1783596, Int.ofNat 2833754, Int.negSucc 7475679, Int.ofNat 8984997,
    Int.negSucc 6504528, Int.ofNat 1015128, Int.ofNat 4850934, Int.negSucc 8018251, Int.ofNat 7846545, Int.negSucc 4392080, Int.negSucc 1690771, Int.ofNat 7699051,
    Int.negSucc 10207218, Int.ofNat 6640538, Int.ofNat 2202757, Int.negSucc 10956487, Int.ofNat 12715922, Int.negSucc 4816426, Int.negSucc 7293754, Int.ofNat 13484211,
    Int.negSucc 8602157, Int.negSucc 2068278, Int.ofNat 8731134, Int.negSucc 7173628, Int.ofNat 1245480, Int.ofNat 3078689, Int.negSucc 3493106, Int.ofNat 1596397,
    Int.ofNat 209691, Int.negSucc 884275, Int.ofNat 703760, Int.negSucc 294202, Int.ofNat 15744, Int.ofNat 82175, Int.negSucc 78882, Int.ofNat 48155,
    Int.negSucc 23032, Int.ofNat 9255, Int.negSucc 3242, Int.ofNat 1018, Int.negSucc 293, Int.ofNat 79, Int.negSucc 20, Int.ofNat 5
],
  [
    Int.ofNat 12846962913, Int.negSucc 25752264522, Int.ofNat 25866608665, Int.negSucc 25927258753, Int.ofNat 25898153920, Int.negSucc 25846949143, Int.ofNat 25804838592, Int.negSucc 25582270996,
    Int.ofNat 24726152184, Int.negSucc 22728769807, Int.ofNat 19365890671, Int.negSucc 14929282169, Int.ofNat 10161814904, Int.negSucc 5928773978, Int.ofNat 2833890447, Int.negSucc 1015082139,
    Int.ofNat 208796176, Int.ofNat 15496017, Int.negSucc 20466672, Int.negSucc 1324225, Int.ofNat 3298210, Int.ofNat 1338783, Int.ofNat 903631, Int.negSucc 7026837,
    Int.ofNat 9704652, Int.negSucc 8245858, Int.ofNat 5223731, Int.negSucc 3424444, Int.ofNat 1218978, Int.ofNat 2229028, Int.negSucc 6003879, Int.ofNat 8526631,
    Int.negSucc 7896129, Int.ofNat 5307426, Int.negSucc 1334055, Int.negSucc 3129956, Int.ofNat 6674224, Int.negSucc 8796004, Int.ofNat 7518502, Int.negSucc 3113319,
    Int.negSucc 2506669, Int.ofNat 7579610, Int.negSucc 9293314, Int.ofNat 7061115, Int.negSucc 1911247, Int.negSucc 5033230, Int.ofNat 10067889, Int.negSucc 10091052,
    Int.ofNat 4378580, Int.ofNat 5125540, Int.negSucc 12360960, Int.ofNat 11772545, Int.negSucc 2807646, Int.negSucc 8453010, Int.ofNat 13292813, Int.negSucc 7998642,
    Int.negSucc 2301257, Int.ofNat 8731134, Int.negSucc 7318584, Int.ofNat 1493207, Int.ofNat 2999555, Int.negSucc 3648713, Int.ofNat 1814596, Int.ofNat 95564,
    Int.negSucc 895925, Int.ofNat 769817, Int.negSucc 349309, Int.ofNat 39456, Int.ofNat 80663, Int.negSucc 85291, Int.ofNat 54314, Int.negSucc 26748,
    Int.ofNat 11002, Int.negSucc 3932, Int.ofNat 1256, Int.negSucc 367, Int.ofNat 100, Int.negSucc 26, Int.ofNat 6, Int.negSucc 1
],
  [
    Int.negSucc 6891067096, Int.ofNat 13691671814, Int.negSucc 13417202961, Int.ofNat 12952548842, Int.negSucc 12292277514, Int.ofNat 11431005841, Int.negSucc 10358766305, Int.ofNat 9066325679,
    Int.negSucc 7565911516, Int.ofNat 5921767220, Int.negSucc 4261377585, Int.ofNat 2752880418, Int.negSucc 1546895491, Int.ofNat 721198447, Int.negSucc 254754462, Int.ofNat 53160212,
    Int.ofNat 1659279, Int.negSucc 1668416, Int.negSucc 5133799, Int.ofNat 6936980, Int.negSucc 6830827, Int.ofNat 7463360, Int.negSucc 8319003, Int.ofNat 7122567,
    Int.negSucc 4364701, Int.ofNat 747756, Int.ofNat 2534815, Int.negSucc 5432192, Int.ofNat 7931293, Int.negSucc 8948951, Int.ofNat 8178520, Int.negSucc 5030335,
    Int.ofNat 521834, Int.ofNat 4164786, Int.negSucc 8076552, Int.ofNat 9692321, Int.negSucc 8638568, Int.ofNat 4593411, Int.ofNat 1490255, Int.negSucc 7199251,
    Int.ofNat 10587654, Int.negSucc 9860000, Int.ofNat 4924599, Int.ofNat 2219026, Int.negSucc 8970396, Int.ofNat 11903743, Int.negSucc 8854093, Int.ofNat 816593,
    Int.ofNat 8381481, Int.negSucc 13173612, Int.ofNat 9913284, Int.negSucc 91933, Int.negSucc 9843352, Int.ofNat 12802944, Int.negSucc 6805728, Int.negSucc 2960445,
    Int.ofNat 8725111, Int.negSucc 7173628, Int.ofNat 1493207, Int.ofNat 2969627, Int.negSucc 3725043, Int.ofNat 1952007, Int.ofNat 9604, Int.negSucc 899003,
    Int.ofNat 820734, Int.negSucc 396525, Int.ofNat 61927, Int.ofNat 78012, Int.negSucc 90657, Int.ofNat 60027, Int.negSucc 30375, Int.ofNat 12773,
    Int.negSucc 4653, Int.ofNat 1511, Int.negSucc 448, Int.ofNat 124, Int.negSucc 32, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 2137492384, Int.negSucc 4221242542, Int.ofNat 4062436099, Int.negSucc 3803645182, Int.ofNat 3455344055, Int.negSucc 3031434574, Int.ofNat 2552086823, Int.negSucc 2042405228,
    Int.ofNat 1534946135, Int.negSucc 1065609432, Int.ofNat 669334670, Int.negSucc 369660567, Int.ofNat 172544553, Int.negSucc 64293259, Int.ofNat 18387389, Int.negSucc 6371221,
    Int.ofNat 6430660, Int.negSucc 7977179, Int.ofNat 7654576, Int.negSucc 6613279, Int.ofNat 4965857, Int.negSucc 3049659, Int.ofNat 351253, Int.ofNat 2731134,
    Int.negSucc 5458177, Int.ofNat 7622335, Int.negSucc 8424798, Int.ofNat 8193451, Int.negSucc 6276331, Int.ofNat 3013346, Int.ofNat 1095334, Int.negSucc 5412968,
    Int.ofNat 8368690, Int.negSucc 9591345, Int.ofNat 8181977, Int.negSucc 4289760, Int.negSucc 976534, Int.ofNat 6593997, Int.negSucc 10108118, Int.ofNat 10241191,
    Int.negSucc 6659661, Int.negSucc 43414, Int.ofNat 6943423, Int.negSucc 11299563, Int.ofNat 10971511, Int.negSucc 5010362, Int.negSucc 3776994, Int.ofNat 11077209,
    Int.negSucc 12786710, Int.ofNat 6969956, Int.ofNat 3075420, Int.negSucc 11083170, Int.ofNat 11823081, Int.negSucc 5071505, Int.negSucc 3930149, Int.ofNat 8661713,
    Int.negSucc 6740147, Int.ofNat 1245480, Int.ofNat 2999555, Int.negSucc 3725043, Int.ofNat 1998895, Int.negSucc 36512, Int.negSucc 898462, Int.ofNat 855193,
    Int.negSucc 432703, Int.ofNat 81054, Int.ofNat 74898, Int.negSucc 94909, Int.ofNat 65059, Int.negSucc 33745, Int.ofNat 14486, Int.negSucc 5373,
    Int.ofNat 1773, Int.negSucc 534, Int.ofNat 150, Int.negSucc 40, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 477954076, Int.ofNat 938985926, Int.negSucc 889476936, Int.ofNat 810967110, Int.negSucc 709343985, Int.ofNat 592224112, Int.negSucc 468744127, Int.ofNat 348339142,
    Int.negSucc 240263647, Int.ofNat 151435933, Int.negSucc 86037784, Int.ofNat 43540181, Int.negSucc 20399349, Int.ofNat 10065262, Int.negSucc 6766698, Int.ofNat 5526155,
    Int.negSucc 4426203, Int.ofNat 2572263, Int.negSucc 392377, Int.negSucc 1939330, Int.ofNat 4296528, Int.negSucc 6303215, Int.ofNat 7963975, Int.negSucc 8531359,
    Int.ofNat 8175520, Int.negSucc 6447363, Int.ofNat 3699696, Int.negSucc 163324, Int.negSucc 3777961, Int.ofNat 7073952, Int.negSucc 9320182, Int.ofNat 9442918,
    Int.negSucc 7397695, Int.ofNat 3401524, Int.ofNat 1931546, Int.negSucc 6863790, Int.ofNat 10241603, Int.negSucc 10502623, Int.ofNat 7157321, Int.negSucc 1233330,
    Int.negSucc 5706083, Int.ofNat 10737842, Int.negSucc 11599788, Int.ofNat 7671804, Int.ofNat 130927, Int.negSucc 8228333, Int.ofNat 12567714, Int.negSucc 10731359,
    Int.ofNat 3071839, Int.ofNat 6249405, Int.negSucc 11750468, Int.ofNat 10199432, Int.negSucc 2906815, Int.negSucc 5030902, Int.ofNat 8453403, Int.negSucc 6025897,
    Int.ofNat 779146, Int.ofNat 3078689, Int.negSucc 3648713, Int.ofNat 1952007, Int.negSucc 36512, Int.negSucc 897853, Int.ofNat 872546, Int.negSucc 455423,
    Int.ofNat 94978, Int.ofNat 72029, Int.negSucc 98040, Int.ofNat 69200, Int.negSucc 36689, Int.ofNat 16051, Int.negSucc 6056, Int.ofNat 2030,
    Int.negSucc 620, Int.ofNat 177, Int.negSucc 48, Int.ofNat 12, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 85886744, Int.negSucc 168083002, Int.ofNat 157008263, Int.negSucc 140083349, Int.ofNat 118660231, Int.negSucc 95261823, Int.ofNat 71755026, Int.negSucc 50538357,
    Int.ofNat 32785423, Int.negSucc 19566606, Int.ofNat 10529933, Int.negSucc 5107458, Int.ofNat 1970465, Int.negSucc 49519, Int.negSucc 1468273, Int.ofNat 3045337,
    Int.negSucc 4517094, Int.ofNat 5994145, Int.negSucc 6968750, Int.ofNat 7641968, Int.negSucc 7513305, Int.ofNat 6774344, Int.negSucc 5150617, Int.ofNat 2795549,
    Int.ofNat 30660, Int.negSucc 3182813, Int.ofNat 5897884, Int.negSucc 8009461, Int.ofNat 8704258, Int.negSucc 7832815, Int.ofNat 5318299, Int.negSucc 1328339,
    Int.negSucc 3074592, Int.ofNat 7183396, Int.negSucc 9582240, Int.ofNat 9431419, Int.negSucc 6587572, Int.ofNat 1290316, Int.ofNat 4632128, Int.negSucc 9344549,
    Int.ofNat 10981250, Int.negSucc 8274060, Int.ofNat 2172117, Int.ofNat 5245814, Int.negSucc 10837208, Int.ofNat 11510368, Int.negSucc 6804100, Int.negSucc 1316496,
    Int.ofNat 8850503, Int.negSucc 11482304, Int.ofNat 7894452, Int.negSucc 505468, Int.negSucc 6043272, Int.ofNat 8003463, Int.negSucc 5054125, Int.ofNat 150265,
    Int.ofNat 3177349, Int.negSucc 3493106, Int.ofNat 1814596, Int.ofNat 9604, Int.negSucc 898462, Int.ofNat 872546, Int.negSucc 463168, Int.ofNat 102311,
    Int.ofNat 70025, Int.negSucc 100086, Int.ofNat 72283, Int.negSucc 39053, Int.ofNat 17380, Int.negSucc 6664, Int.ofNat 2268, Int.negSucc 703,
    Int.ofNat 203, Int.negSucc 55, Int.ofNat 14, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 12000148, Int.ofNat 23286829, Int.negSucc 21248643, Int.ofNat 18129503, Int.negSucc 14286167, Int.ofNat 10178031, Int.negSucc 6140835, Int.ofNat 2604508,
    Int.ofNat 402569, Int.negSucc 2630536, Int.ofNat 4426197, Int.negSucc 5611124, Int.ofNat 6688053, Int.negSucc 7315532, Int.ofNat 7912543, Int.negSucc 7971432,
    Int.ofNat 7795874, Int.negSucc 6962164, Int.ofNat 5663988, Int.negSucc 3796627, Int.ofNat 1393024, Int.ofNat 1187997, Int.negSucc 4038232, Int.ofNat 6378795,
    Int.negSucc 8310117, Int.ofNat 9027172, Int.negSucc 8537661, Int.ofNat 6639962, Int.negSucc 3305196, Int.negSucc 638227, Int.ofNat 4993682, Int.negSucc 8311573,
    Int.ofNat 10046493, Int.negSucc 9466432, Int.ofNat 6167682, Int.negSucc 1266186, Int.negSucc 4584492, Int.ofNat 9183846, Int.negSucc 10960428, Int.ofNat 9273596,
    Int.negSucc 3822587, Int.negSucc 3123120, Int.ofNat 9095674, Int.negSucc 11727174, Int.ofNat 9056163, Int.negSucc 2536627, Int.negSucc 5088579, Int.ofNat 10311800,
    Int.negSucc 10088135, Int.ofNat 5039708, Int.ofNat 1860808, Int.negSucc 6744469, Int.ofNat 7238449, Int.negSucc 3873787, Int.negSucc 563231, Int.ofNat 3253220,
    Int.negSucc 3254586, Int.ofNat 1596397, Int.ofNat 95564, Int.negSucc 899003, Int.ofNat 855193, Int.negSucc 455423, Int.ofNat 102311, Int.ofNat 69307,
    Int.negSucc 101093, Int.ofNat 74183, Int.negSucc 40706, Int.ofNat 18395, Int.negSucc 7158, Int.ofNat 2471, Int.negSucc 776, Int.ofNat 227,
    Int.negSucc 63, Int.ofNat 16, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_HH_bxc4_p8 : List (List Int) := [
  [
    Int.negSucc 1200241, Int.ofNat 2615112, Int.negSucc 2885293, Int.ofNat 3515206, Int.negSucc 4094459, Int.ofNat 4869977, Int.negSucc 5466121, Int.ofNat 6093647,
    Int.negSucc 6480011, Int.ofNat 6780807, Int.negSucc 6855728, Int.ofNat 6739434, Int.negSucc 6427539, Int.ofNat 5783623, Int.negSucc 4959261, Int.ofNat 3677958,
    Int.negSucc 2265035, Int.ofNat 412310, Int.ofNat 1433399, Int.negSucc 3455643, Int.ofNat 5225790, Int.negSucc 6652768, Int.ofNat 7520189, Int.negSucc 7455667,
    Int.ofNat 6618986, Int.negSucc 4616587, Int.ofNat 1975333, Int.ofNat 1262696, Int.negSucc 4473317, Int.ofNat 6925562, Int.negSucc 8337552, Int.ofNat 7775437,
    Int.negSucc 5598451, Int.ofNat 1819251, Int.ofNat 2730643, Int.negSucc 6538844, Int.ofNat 8944120, Int.negSucc 8417043, Int.ofNat 5185965, Int.negSucc 147361,
    Int.negSucc 5456943, Int.ofNat 8845950, Int.negSucc 8902714, Int.ofNat 5322515, Int.ofNat 993552, Int.negSucc 6603510, Int.ofNat 9164575, Int.negSucc 7441017,
    Int.ofNat 1939246, Int.ofNat 3880624, Int.negSucc 6953610, Int.ofNat 6137499, Int.negSucc 2565330, Int.negSucc 1270232, Int.ofNat 3260715, Int.negSucc 2932560,
    Int.ofNat 1313423, Int.ofNat 209691, Int.negSucc 895925, Int.ofNat 820734, Int.negSucc 432703, Int.ofNat 94978, Int.ofNat 70025, Int.negSucc 101093,
    Int.ofNat 74825, Int.negSucc 41556, Int.ofNat 19031, Int.negSucc 7508, Int.ofNat 2628, Int.negSucc 836, Int.ofNat 248, Int.negSucc 70,
    Int.ofNat 19, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2090056, Int.negSucc 4183342, Int.ofNat 4136580, Int.negSucc 4086883, Int.ofNat 3951000, Int.negSucc 3792836, Int.ofNat 3492703, Int.negSucc 3158861,
    Int.ofNat 2627826, Int.negSucc 2071030, Int.ofNat 1277601, Int.negSucc 488432, Int.negSucc 541234, Int.ofNat 1507886, Int.negSucc 2647751, Int.ofNat 3624726,
    Int.negSucc 4602623, Int.ofNat 5281199, Int.negSucc 5693080, Int.ofNat 5677734, Int.negSucc 5124307, Int.ofNat 4117651, Int.negSucc 2481491, Int.ofNat 585123,
    Int.ofNat 1650049, Int.negSucc 3683240, Int.ofNat 5355297, Int.negSucc 6247580, Int.ofNat 6033253, Int.negSucc 4767588, Int.ofNat 2321616, Int.ofNat 663285,
    Int.negSucc 3740388, Int.ofNat 6091210, Int.negSucc 6905101, Int.ofNat 5988508, Int.negSucc 3155542, Int.negSucc 714905, Int.ofNat 4503834, Int.negSucc 6993746,
    Int.ofNat 6929401, Int.negSucc 4304732, Int.negSucc 117002, Int.ofNat 4769892, Int.negSucc 7406491, Int.ofNat 7046584, Int.negSucc 3624142, Int.negSucc 1337583,
    Int.ofNat 5268423, Int.negSucc 6575452, Int.ofNat 4749609, Int.negSucc 1237607, Int.negSucc 1878759, Int.ofNat 3161439, Int.negSucc 2533397, Int.ofNat 987279,
    Int.ofNat 336557, Int.negSucc 884275, Int.ofNat 769817, Int.negSucc 396525, Int.ofNat 81054, Int.ofNat 72029, Int.negSucc 100086, Int.ofNat 74183,
    Int.negSucc 41556, Int.ofNat 19247, Int.negSucc 7689, Int.ofNat 2726, Int.negSucc 879, Int.ofNat 264, Int.negSucc 75, Int.ofNat 20,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 149001, Int.negSucc 425574, Int.ofNat 468811, Int.negSucc 760381, Int.ofNat 984318, Int.negSucc 1431546, Int.ofNat 1840218, Int.negSucc 2417200,
    Int.ofNat 2989471, Int.negSucc 3631392, Int.ofNat 4295923, Int.negSucc 4878579, Int.ofNat 5488175, Int.negSucc 5817701, Int.ofNat 6137531, Int.negSucc 5971430,
    Int.ofNat 5713038, Int.negSucc 4841884, Int.ofNat 3779759, Int.negSucc 2180965, Int.ofNat 357035, Int.ofNat 1624424, Int.negSucc 3687870, Int.ofNat 5267402,
    Int.negSucc 6551341, Int.ofNat 6742501, Int.negSucc 6170481, Int.ofNat 4435615, Int.negSucc 1801320, Int.negSucc 1160168, Int.ofNat 4361896, Int.negSucc 6477189,
    Int.ofNat 7504343, Int.negSucc 6653835, Int.ofNat 3924158, Int.negSucc 316346, Int.negSucc 3949190, Int.ofNat 6820488, Int.negSucc 7685549, Int.ofNat 6136771,
    Int.negSucc 1953553, Int.negSucc 2643373, Int.ofNat 6430525, Int.negSucc 7850677, Int.ofNat 5593644, Int.negSucc 1552779, Int.negSucc 2985359, Int.ofNat 5989457,
    Int.negSucc 5628881, Int.ofNat 3192401, Int.negSucc 14412, Int.negSucc 2310421, Int.ofNat 2933478, Int.negSucc 2073090, Int.ofNat 643672, Int.ofNat 459205,
    Int.negSucc 858917, Int.ofNat 703760, Int.negSucc 349309, Int.ofNat 61927, Int.ofNat 74898, Int.negSucc 98040, Int.ofNat 72283, Int.negSucc 40706,
    Int.ofNat 19031, Int.negSucc 7689, Int.ofNat 2760, Int.negSucc 901, Int.ofNat 274, Int.negSucc 79, Int.ofNat 22, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1647995, Int.ofNat 3383980, Int.negSucc 3386315, Int.ofNat 3558233, Int.negSucc 3639795, Int.ofNat 3869503, Int.negSucc 3998838, Int.ofNat 4234108,
    Int.negSucc 4353420, Int.ofNat 4509594, Int.negSucc 4530402, Int.ofNat 4491377, Int.negSucc 4299759, Int.ofNat 3937246, Int.negSucc 3420061, Int.ofNat 2643079,
    Int.negSucc 1745496, Int.ofNat 582578, Int.ofNat 606685, Int.negSucc 1918070, Int.ofNat 3090293, Int.negSucc 4076372, Int.ofNat 4716161, Int.negSucc 4802203,
    Int.ofNat 4390090, Int.negSucc 3254066, Int.ofNat 1677602, Int.ofNat 306143, Int.negSucc 2343841, Int.ofNat 3969632, Int.negSucc 5029234, Int.ofNat 4901051,
    Int.negSucc 3797107, Int.ofNat 1669480, Int.ofNat 1037808, Int.negSucc 3388224, Int.ofNat 5078424, Int.negSucc 5067110, Int.ofNat 3490897, Int.negSucc 794414,
    Int.negSucc 2465762, Int.ofNat 4575064, Int.negSucc 5002562, Int.ofNat 3456302, Int.negSucc 218793, Int.negSucc 2751570, Int.ofNat 4387849, Int.negSucc 4009859,
    Int.ofNat 1631015, Int.ofNat 986892, Int.negSucc 2514116, Int.ofNat 2577309, Int.negSucc 1577532, Int.ofNat 309982, Int.ofNat 561631, Int.negSucc 815827,
    Int.ofNat 624782, Int.negSucc 294202, Int.ofNat 39456, Int.ofNat 78012, Int.negSucc 94909, Int.ofNat 69200, Int.negSucc 39053, Int.ofNat 18395,
    Int.negSucc 7508, Int.ofNat 2726, Int.negSucc 901, Int.ofNat 277, Int.negSucc 81, Int.ofNat 22, Int.negSucc 6, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1306234, Int.negSucc 2579607, Int.ofNat 2577737, Int.negSucc 2510002, Int.ofNat 2458460, Int.negSucc 2341497, Int.ofNat 2211672, Int.negSucc 2020296,
    Int.ofNat 1775383, Int.negSucc 1481477, Int.ofNat 1089195, Int.negSucc 676772, Int.ofNat 132079, Int.ofNat 379542, Int.negSucc 1023281, Int.ofNat 1553203,
    Int.negSucc 2156425, Int.ofNat 2548694, Int.negSucc 2887962, Int.ofNat 2938418, Int.negSucc 2774831, Int.ofNat 2324661, Int.negSucc 1555891, Int.ofNat 643840,
    Int.ofNat 511504, Int.negSucc 1523215, Int.ofNat 2465640, Int.negSucc 2955490, Int.ofNat 2969525, Int.negSucc 2440198, Int.ofNat 1300988, Int.ofNat 56974,
    Int.negSucc 1570935, Int.ofNat 2682860, Int.negSucc 3137406, Int.ofNat 2809487, Int.negSucc 1539798, Int.negSucc 111880, Int.ofNat 1817320, Int.negSucc 2940540,
    Int.ofNat 2926666, Int.negSucc 1915633, Int.ofNat 77979, Int.ofNat 1871686, Int.negSucc 2945236, Int.ofNat 2987280, Int.negSucc 1738490, Int.negSucc 164144,
    Int.ofNat 1678885, Int.negSucc 2475432, Int.ofNat 2116745, Int.negSucc 1080005, Int.ofNat 12114, Int.ofNat 631134, Int.negSucc 753166, Int.ofNat 536136,
    Int.negSucc 234830, Int.ofNat 15744, Int.ofNat 80663, Int.negSucc 90657, Int.ofNat 65059, Int.negSucc 36689, Int.ofNat 17380, Int.negSucc 7158,
    Int.ofNat 2628, Int.negSucc 879, Int.ofNat 274, Int.negSucc 81, Int.ofNat 23, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 156813, Int.ofNat 223749, Int.negSucc 229808, Int.ofNat 59614, Int.ofNat 24275, Int.negSucc 271736, Int.ofNat 451703, Int.negSucc 767153,
    Int.ofNat 1041284, Int.negSucc 1398455, Int.ofNat 1743175, Int.negSucc 2086056, Int.ofNat 2439322, Int.negSucc 2673441, Int.ofNat 2922907, Int.negSucc 2922349,
    Int.ofNat 2914816, Int.negSucc 2560374, Int.ofNat 2153800, Int.negSucc 1410855, Int.ofNat 578989, Int.ofNat 404258, Int.negSucc 1447162, Int.ofNat 2289921,
    Int.negSucc 3048071, Int.ofNat 3243432, Int.negSucc 3130457, Int.ofNat 2370159, Int.negSucc 1181154, Int.negSucc 235958, Int.ofNat 1845660, Int.negSucc 2925057,
    Int.ofNat 3583647, Int.negSucc 3277054, Int.ofNat 2080538, Int.negSucc 439230, Int.negSucc 1638936, Int.ofNat 3012533, Int.negSucc 3551551, Int.ofNat 2952709,
    Int.negSucc 1055742, Int.negSucc 966024, Int.ofNat 2754060, Int.negSucc 3523722, Int.ofNat 2589968, Int.negSucc 1038205, Int.negSucc 873732, Int.ofNat 2250029,
    Int.negSucc 2218795, Int.ofNat 1594535, Int.negSucc 616336, Int.negSucc 228865, Int.ofNat 660112, Int.negSucc 671887, Int.ofNat 442003, Int.negSucc 174976,
    Int.negSucc 7120, Int.ofNat 82175, Int.negSucc 85291, Int.ofNat 60027, Int.negSucc 33745, Int.ofNat 16051, Int.negSucc 6664, Int.ofNat 2471,
    Int.negSucc 836, Int.ofNat 264, Int.negSucc 79, Int.ofNat 22, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 569758, Int.ofNat 1193701, Int.negSucc 1192669, Int.ofNat 1297198, Int.negSucc 1346190, Int.ofNat 1491022, Int.negSucc 1579449, Int.ofNat 1743519,
    Int.negSucc 1849416, Int.ofNat 1995762, Int.negSucc 2081088, Int.ofNat 2154049, Int.negSucc 2162777, Int.ofNat 2092832, Int.negSucc 1957904, Int.ofNat 1681300,
    Int.negSucc 1347825, Int.ofNat 845507, Int.negSucc 313581, Int.negSucc 337785, Int.ofNat 961684, Int.negSucc 1556417, Int.ofNat 2036252, Int.negSucc 2276853,
    Int.ofNat 2311209, Int.negSucc 1961155, Int.ofNat 1374417, Int.negSucc 493445, Int.negSucc 511650, Int.ofNat 1425975, Int.negSucc 2189047, Int.ofNat 2412253,
    Int.negSucc 2197778, Int.ofNat 1400519, Int.negSucc 188322, Int.negSucc 1003289, Int.ofNat 2088725, Int.negSucc 2425128, Int.ofNat 2047811, Int.negSucc 1030787,
    Int.negSucc 499313, Int.ofNat 1668010, Int.negSucc 2260176, Int.ofNat 1985083, Int.negSucc 752565, Int.negSucc 515749, Int.ofNat 1483752, Int.negSucc 1740569,
    Int.ofNat 1063672, Int.negSucc 218908, Int.negSucc 399547, Int.ofNat 646955, Int.negSucc 575741, Int.ofNat 347180, Int.negSucc 118224, Int.negSucc 27310,
    Int.ofNat 82017, Int.negSucc 78882, Int.ofNat 54314, Int.negSucc 30375, Int.ofNat 14486, Int.negSucc 6056, Int.ofNat 2268, Int.negSucc 776,
    Int.ofNat 248, Int.negSucc 75, Int.ofNat 22, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 574479, Int.negSucc 1141946, Int.ofNat 1151720, Int.negSucc 1146939, Int.ofNat 1153445, Int.negSucc 1143926, Int.ofNat 1134516, Int.negSucc 1107180,
    Int.ofNat 1063330, Int.negSucc 1000483, Int.ofNat 900833, Int.negSucc 784426, Int.ofNat 612030, Int.negSucc 432222, Int.ofNat 187019, Int.ofNat 45088,
    Int.negSucc 330843, Int.ofNat 570527, Int.negSucc 822320, Int.ofNat 989011, Int.negSucc 1100674, Int.ofNat 1100619, Int.negSucc 980071, Int.ofNat 761526,
    Int.negSucc 407446, Int.ofNat 30117, Int.ofNat 405039, Int.negSucc 743434, Int.ofNat 985333, Int.negSucc 1036646, Int.ofNat 869086, Int.negSucc 540088,
    Int.ofNat 46442, Int.ofNat 428690, Int.negSucc 819815, Int.ofNat 989647, Int.negSucc 860100, Int.ofNat 505319, Int.ofNat 32105, Int.negSucc 532312,
    Int.ofNat 827630, Int.negSucc 825111, Int.ofNat 479453, Int.ofNat 60893, Int.negSucc 551023, Int.ofNat 851372, Int.negSucc 760227, Int.ofNat 373392,
    Int.ofNat 88881, Int.negSucc 495777, Int.ofNat 595872, Int.negSucc 470700, Int.ofNat 256569, Int.negSucc 67619, Int.negSucc 43448, Int.ofNat 79877,
    Int.negSucc 71585, Int.ofNat 48155, Int.negSucc 26748, Int.ofNat 12773, Int.negSucc 5373, Int.ofNat 2030, Int.negSucc 703, Int.ofNat 227,
    Int.negSucc 70, Int.ofNat 20, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_HH_bxc4_p9 : List (List Int) := [
  [
    Int.negSucc 238634, Int.ofNat 441403, Int.negSucc 453766, Int.ofNat 395261, Int.negSucc 380227, Int.ofNat 297715, Int.negSucc 249018, Int.ofNat 141109,
    Int.negSucc 52670, Int.negSucc 78240, Int.ofNat 207269, Int.negSucc 349745, Int.ofNat 507453, Int.negSucc 635706, Int.ofNat 789502, Int.negSucc 861755,
    Int.ofNat 955730, Int.negSucc 922364, Int.ofNat 889314, Int.negSucc 716509, Int.ofNat 512844, Int.negSucc 219529, Int.negSucc 121953, Int.ofNat 433722,
    Int.negSucc 766379, Int.ofNat 926650, Int.negSucc 1027769, Int.ofNat 892980, Int.negSucc 617235, Int.ofNat 216801, Int.ofNat 303747, Int.negSucc 695297,
    Int.ofNat 1025599, Int.negSucc 1048323, Int.ofNat 800855, Int.negSucc 376050, Int.negSucc 263865, Int.ofNat 721460, Int.negSucc 1002132, Int.ofNat 942952,
    Int.negSucc 458057, Int.negSucc 87692, Int.ofNat 660260, Int.negSucc 987179, Int.ofNat 811870, Int.negSucc 495085, Int.negSucc 18744, Int.ofNat 455907,
    Int.negSucc 522611, Int.ofNat 515711, Int.negSucc 363937, Int.ofNat 174592, Int.negSucc 25380, Int.negSucc 54729, Int.ofNat 75706, Int.negSucc 63633,
    Int.ofNat 41798, Int.negSucc 23032, Int.ofNat 11002, Int.negSucc 4653, Int.ofNat 1773, Int.negSucc 620, Int.ofNat 203, Int.negSucc 63,
    Int.ofNat 19, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 37479, Int.ofNat 103328, Int.negSucc 97243, Int.ofNat 146930, Int.negSucc 163937, Int.ofNat 233161, Int.negSucc 273285, Int.ofNat 357635,
    Int.negSucc 418153, Int.ofNat 507844, Int.negSucc 580111, Int.ofNat 657143, Int.negSucc 723052, Int.ofNat 760178, Int.negSucc 790552, Int.ofNat 755300,
    Int.negSucc 714294, Int.ofNat 581659, Int.negSucc 441808, Int.ofNat 216196, Int.ofNat 15130, Int.negSucc 276821, Int.ofNat 530376, Int.negSucc 715425,
    Int.ofNat 860036, Int.negSucc 842979, Int.ofNat 746271, Int.negSucc 483558, Int.ofNat 134157, Int.ofNat 243509, Int.negSucc 636146, Int.ofNat 846819,
    Int.negSucc 932634, Int.ofNat 756069, Int.negSucc 372887, Int.negSucc 73200, Int.ofNat 586707, Int.negSucc 846823, Int.ofNat 874570, Int.negSucc 620465,
    Int.ofNat 72606, Int.ofNat 406694, Int.negSucc 771635, Int.ofNat 845010, Int.negSucc 497490, Int.ofNat 104239, Int.ofNat 305766, Int.negSucc 536679,
    Int.ofNat 418060, Int.negSucc 262624, Int.ofNat 104661, Int.ofNat 7261, Int.negSucc 60954, Int.ofNat 69706, Int.negSucc 55319, Int.ofNat 35489,
    Int.negSucc 19384, Int.ofNat 9255, Int.negSucc 3932, Int.ofNat 1511, Int.negSucc 534, Int.ofNat 177, Int.negSucc 55, Int.ofNat 16,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 128332, Int.negSucc 265536, Int.ofNat 266787, Int.negSucc 285287, Int.ofNat 295785, Int.negSucc 321834, Int.ofNat 339039, Int.negSucc 368293,
    Int.ofNat 387297, Int.negSucc 412314, Int.ofNat 425096, Int.negSucc 434982, Int.ofNat 430359, Int.negSucc 411954, Int.ofNat 377402, Int.negSucc 319311,
    Int.ofNat 245895, Int.negSucc 146017, Int.ofNat 36684, Int.ofNat 88463, Int.negSucc 209894, Int.ofNat 319940, Int.negSucc 406417, Int.ofNat 445740,
    Int.negSucc 441766, Int.ofNat 369248, Int.negSucc 248019, Int.ofNat 79907, Int.ofNat 112394, Int.negSucc 280243, Int.ofNat 416999, Int.negSucc 452852,
    Int.ofNat 403892, Int.negSucc 254392, Int.ofNat 27702, Int.ofNat 187698, Int.negSucc 381651, Int.ofNat 439943, Int.negSucc 367280, Int.ofNat 186896,
    Int.ofNat 85566, Int.negSucc 289825, Int.ofNat 392057, Int.negSucc 347376, Int.ofNat 136831, Int.ofNat 74674, Int.negSucc 232938, Int.ofNat 278579,
    Int.negSucc 172815, Int.ofNat 48810, Int.ofNat 30096, Int.negSucc 62465, Int.ofNat 62281, Int.negSucc 46969, Int.ofNat 29449, Int.negSucc 15938,
    Int.ofNat 7600, Int.negSucc 3242, Int.ofNat 1256, Int.negSucc 448, Int.ofNat 150, Int.negSucc 48, Int.ofNat 14, Int.negSucc 4,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 99413, Int.ofNat 194776, Int.negSucc 199206, Int.ofNat 195465, Int.negSucc 199183, Int.ofNat 194599, Int.negSucc 195318, Int.ofNat 187775,
    Int.negSucc 182147, Int.ofNat 168915, Int.negSucc 153099, Int.ofNat 131630, Int.negSucc 102639, Int.ofNat 72008, Int.negSucc 29970, Int.negSucc 7188,
    Int.ofNat 56342, Int.negSucc 92254, Int.ofNat 135281, Int.negSucc 157473, Int.ofNat 176145, Int.negSucc 171825, Int.ofNat 151360, Int.negSucc 115938,
    Int.ofNat 58010, Int.negSucc 3768, Int.negSucc 64451, Int.ofNat 108121, Int.negSucc 142410, Int.ofNat 144672, Int.negSucc 115442, Int.ofNat 70718,
    Int.ofNat 1652, Int.negSucc 58938, Int.ofNat 107718, Int.negSucc 125361, Int.ofNat 100304, Int.negSucc 60018, Int.negSucc 7244, Int.ofNat 60819,
    Int.negSucc 85789, Int.ofNat 86545, Int.negSucc 43941, Int.negSucc 12947, Int.ofNat 55131, Int.negSucc 92927, Int.ofNat 81600, Int.negSucc 44042,
    Int.ofNat 7571, Int.ofNat 43814, Int.negSucc 60026, Int.ofNat 53961, Int.negSucc 38902, Int.ofNat 23865, Int.negSucc 12795, Int.ofNat 6092,
    Int.negSucc 2609, Int.ofNat 1018, Int.negSucc 367, Int.ofNat 124, Int.negSucc 40, Int.ofNat 12, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 43769, Int.negSucc 80413, Int.ofNat 84154, Int.negSucc 73760, Int.ofNat 73441, Int.negSucc 59485, Int.ofNat 53945, Int.negSucc 36093,
    Int.ofNat 24068, Int.negSucc 2569, Int.negSucc 16513, Int.ofNat 39956, Int.negSucc 64721, Int.ofNat 86075, Int.negSucc 111795, Int.ofNat 124417,
    Int.negSucc 142363, Int.ofNat 138351, Int.negSucc 137467, Int.ofNat 111535, Int.negSucc 83901, Int.ofNat 39326, Int.ofNat 11245, Int.negSucc 58045,
    Int.ofNat 109546, Int.negSucc 132180, Int.ofNat 149863, Int.negSucc 127662, Int.ofNat 88137, Int.negSucc 28566, Int.negSucc 48475, Int.ofNat 101955,
    Int.negSucc 149897, Int.ofNat 146820, Int.negSucc 107814, Int.ofNat 45290, Int.ofNat 48708, Int.negSucc 105671, Int.ofNat 139752, Int.negSucc 122266,
    Int.ofNat 44905, Int.ofNat 27670, Int.negSucc 102830, Int.ofNat 137623, Int.negSucc 98498, Int.ofNat 58226, Int.ofNat 7292, Int.negSucc 56220,
    Int.ofNat 49789, Int.negSucc 54655, Int.ofNat 45317, Int.negSucc 31399, Int.ofNat 18872, Int.negSucc 10025, Int.ofNat 4764, Int.negSucc 2047,
    Int.ofNat 804, Int.negSucc 293, Int.ofNat 100, Int.negSucc 32, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 7124, Int.ofNat 9253, Int.negSucc 11001, Int.ofNat 2889, Int.negSucc 1130, Int.negSucc 9985, Int.ofNat 15554, Int.negSucc 29286,
    Int.ofNat 38706, Int.negSucc 53936, Int.ofNat 66442, Int.negSucc 80794, Int.ofNat 94108, Int.negSucc 103616, Int.ofNat 113412, Int.negSucc 112882,
    Int.ofNat 113082, Int.negSucc 97820, Int.ofNat 82634, Int.negSucc 51803, Int.ofNat 19974, Int.ofNat 19410, Int.negSucc 59491, Int.ofNat 91097,
    Int.negSucc 119730, Int.ofNat 123442, Int.negSucc 117550, Int.ofNat 83685, Int.negSucc 36122, Int.negSucc 19135, Int.ofNat 80801, Int.negSucc 116318,
    Int.ofNat 137571, Int.negSucc 117708, Int.ofNat 66679, Int.negSucc 4042, Int.negSucc 74455, Int.ofNat 115342, Int.negSucc 126302, Int.ofNat 95005,
    Int.negSucc 17026, Int.negSucc 50252, Int.ofNat 106639, Int.negSucc 122767, Int.ofNat 75786, Int.negSucc 27654, Int.negSucc 28472, Int.ofNat 62708,
    Int.negSucc 47449, Int.ofNat 36878, Int.negSucc 24677, Int.ofNat 14554, Int.negSucc 7662, Int.ofNat 3634, Int.negSucc 1567, Int.ofNat 620,
    Int.negSucc 228, Int.ofNat 79, Int.negSucc 26, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6418, Int.ofNat 15017, Int.negSucc 14772, Int.ofNat 18801, Int.negSucc 20529, Int.ofNat 26217, Int.negSucc 29850, Int.ofNat 36759,
    Int.negSucc 41958, Int.ofNat 49180, Int.negSucc 55076, Int.ofNat 61015, Int.negSucc 65946, Int.ofNat 68273, Int.negSucc 69713, Int.ofNat 65751,
    Int.negSucc 60765, Int.ofNat 48592, Int.negSucc 35177, Int.ofNat 15461, Int.ofNat 5241, Int.negSucc 27425, Int.ofNat 49028, Int.negSucc 64100,
    Int.ofNat 75313, Int.negSucc 72970, Int.ofNat 63040, Int.negSucc 40138, Int.ofNat 9124, Int.ofNat 22931, Int.negSucc 56375, Int.ofNat 73940,
    Int.negSucc 80216, Int.ofNat 65192, Int.negSucc 31689, Int.negSucc 5882, Int.ofNat 49443, Int.negSucc 71630, Int.ofNat 73449, Int.negSucc 52741,
    Int.ofNat 6466, Int.ofNat 33630, Int.negSucc 63999, Int.ofNat 71226, Int.negSucc 43083, Int.ofNat 11985, Int.ofNat 19806, Int.negSucc 38343,
    Int.ofNat 29075, Int.negSucc 18870, Int.ofNat 10938, Int.negSucc 5710, Int.ofNat 2704, Int.negSucc 1169, Int.ofNat 466, Int.negSucc 173,
    Int.ofNat 60, Int.negSucc 20, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 7376, Int.negSucc 15231, Int.ofNat 15604, Int.negSucc 16891, Int.ofNat 18086, Int.negSucc 20046, Int.ofNat 21927, Int.negSucc 24283,
    Int.ofNat 26541, Int.negSucc 28805, Int.ofNat 30877, Int.negSucc 32298, Int.ofNat 33315, Int.negSucc 32919, Int.ofNat 31781, Int.negSucc 28600,
    Int.ofNat 24294, Int.negSucc 17855, Int.ofNat 10095, Int.negSucc 1108, Int.negSucc 8827, Int.ofNat 17912, Int.negSucc 26652, Int.ofNat 31876,
    Int.negSucc 34634, Int.ofNat 32221, Int.negSucc 25441, Int.ofNat 14832, Int.negSucc 163, Int.negSucc 13454, Int.ofNat 27075, Int.negSucc 34036,
    Int.ofNat 34770, Int.negSucc 27937, Int.ofNat 12430, Int.ofNat 3982, Int.negSucc 22072, Int.ofNat 32182, Int.negSucc 32097, Int.ofNat 23427,
    Int.negSucc 3812, Int.negSucc 14438, Int.ofNat 27428, Int.negSucc 31278, Int.ofNat 20322, Int.negSucc 5613, Int.negSucc 8103, Int.ofNat 16732,
    Int.negSucc 14032, Int.ofNat 8006, Int.negSucc 4148, Int.ofNat 1960, Int.negSucc 850, Int.ofNat 341, Int.negSucc 128, Int.ofNat 45,
    Int.negSucc 15, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_HH_bxc4_M : List (List Int) := st_HH_bxc4_p0 ++ st_HH_bxc4_p1 ++ st_HH_bxc4_p2 ++ st_HH_bxc4_p3 ++ st_HH_bxc4_p4 ++ st_HH_bxc4_p5 ++ st_HH_bxc4_p6 ++ st_HH_bxc4_p7 ++ st_HH_bxc4_p8 ++ st_HH_bxc4_p9
def st_HH_bxc4 : List (List Int) × Nat := (st_HH_bxc4_M, 8054952359486465)
private theorem cert_HH_bxc4_s0 :
    bsCheckConv80Slice (bsPrepBCx false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 0 (st_HH_bxc4).1 7966299083700450 = true := by decide +kernel
private theorem cert_HH_bxc4_s1 :
    bsCheckConv80Slice (bsPrepBCx false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 16 (st_HH_bxc4).1 83584074237194 = true := by decide +kernel
private theorem cert_HH_bxc4_s2 :
    bsCheckConv80Slice (bsPrepBCx false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 32 (st_HH_bxc4).1 50048303873 = true := by decide +kernel
private theorem cert_HH_bxc4_s3 :
    bsCheckConv80Slice (bsPrepBCx false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 48 (st_HH_bxc4).1 11334361196 = true := by decide +kernel
private theorem cert_HH_bxc4_s4 :
    bsCheckConv80Slice (bsPrepBCx false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 64 (st_HH_bxc4).1 1526938169 = true := by decide +kernel
private theorem cert_HH_bxc4_sj :
    bsCheckConv80Join (bsPrepBCx false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs) st_HH_bxc4 7966299083700450 83584074237194 50048303873 11334361196 1526938169 = true := by decide +kernel

theorem cert_HH_bxc4 :
    bTube2DEq (fStageBCxChunk false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_HH_bxc4 = true :=
  cert_fStageBCxChunk_split5 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs st_HH_bxc4
    7966299083700450 83584074237194 50048303873 11334361196 1526938169 cert_HH_bxc4_s0 cert_HH_bxc4_s1 cert_HH_bxc4_s2 cert_HH_bxc4_s3 cert_HH_bxc4_s4 cert_HH_bxc4_sj

end TruthMines.UnconditionalPrimeGaps

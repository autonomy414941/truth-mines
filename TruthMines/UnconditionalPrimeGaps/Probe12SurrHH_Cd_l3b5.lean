import TruthMines.UnconditionalPrimeGaps.Probe12SurrHH_Cd_l3b4

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_HH_l3b_c5_fst_p0 : List (List Int) := [
  [
    Int.ofNat 414599460125, Int.ofNat 514023398966, Int.negSucc 1977303935113, Int.ofNat 655317494011, Int.ofNat 1584617008415, Int.negSucc 1739437135196, Int.ofNat 297332504931, Int.ofNat 598835878846,
    Int.negSucc 442363260262, Int.ofNat 45080609815, Int.ofNat 98637559382, Int.negSucc 68663534735, Int.ofNat 23791530079, Int.negSucc 5111236381, Int.ofNat 691219876, Int.negSucc 46311553,
    Int.negSucc 2133568, Int.negSucc 147181, Int.negSucc 1291052, Int.ofNat 1227148, Int.ofNat 1013613, Int.ofNat 138871, Int.ofNat 31339, Int.negSucc 1984884,
    Int.ofNat 616655, Int.ofNat 1375755, Int.negSucc 1560385, Int.ofNat 479745, Int.ofNat 1030224, Int.negSucc 1035950, Int.negSucc 62632, Int.ofNat 379367,
    Int.negSucc 101655, Int.ofNat 54396, Int.negSucc 63210, Int.negSucc 85570, Int.ofNat 39547, Int.ofNat 214128, Int.ofNat 10017, Int.negSucc 453838,
    Int.negSucc 137167, Int.ofNat 635478, Int.ofNat 586056, Int.ofNat 872954, Int.negSucc 10079869, Int.ofNat 33748256, Int.negSucc 83152997, Int.ofNat 47248876,
    Int.ofNat 440563284, Int.negSucc 1500612832, Int.ofNat 2060842678, Int.negSucc 412536691, Int.negSucc 3195044909, Int.ofNat 5626598527, Int.negSucc 4415772491, Int.ofNat 1423000415
],
  [
    Int.ofNat 7931135093130, Int.negSucc 9854350687624, Int.negSucc 2132903611367, Int.ofNat 9130675988237, Int.negSucc 7261328519206, Int.ofNat 1719345047075, Int.ofNat 1425678407815, Int.negSucc 1279360812819,
    Int.ofNat 207813344511, Int.ofNat 245599601931, Int.negSucc 174898820147, Int.ofNat 43664276846, Int.ofNat 2668175006, Int.negSucc 5212948662, Int.ofNat 1789283717, Int.negSucc 356652482,
    Int.ofNat 46056453, Int.negSucc 2817034, Int.ofNat 1769544, Int.negSucc 1540218, Int.negSucc 998848, Int.negSucc 5923, Int.ofNat 33116, Int.ofNat 1862602,
    Int.negSucc 772294, Int.negSucc 1095886, Int.ofNat 1450462, Int.negSucc 713624, Int.negSucc 766120, Int.ofNat 1143096, Int.negSucc 123158, Int.negSucc 454088,
    Int.ofNat 196714, Int.ofNat 30628, Int.ofNat 44345, Int.negSucc 33076, Int.negSucc 182844, Int.ofNat 28838, Int.ofNat 459135, Int.ofNat 58840,
    Int.negSucc 967540, Int.negSucc 520672, Int.ofNat 606329, Int.ofNat 8354378, Int.negSucc 28501761, Int.ofNat 71974731, Int.negSucc 24685236, Int.negSucc 711929793,
    Int.ofNat 2687579582, Int.negSucc 4106076878, Int.ofNat 253043543, Int.ofNat 10632378164, Int.negSucc 20567541142, Int.ofNat 17165907893, Int.ofNat 786068553, Int.negSucc 18360350155
],
  [
    Int.ofNat 8907589140608, Int.negSucc 11551330172593, Int.negSucc 1518452828284, Int.ofNat 10171058317350, Int.negSucc 9078584638299, Int.ofNat 2791025610189, Int.ofNat 1496342585597, Int.negSucc 1749780277809,
    Int.ofNat 446508160765, Int.ofNat 260618427822, Int.negSucc 247065778646, Int.ofNat 82380821671, Int.negSucc 8119784853, Int.negSucc 3580393965, Int.ofNat 1728660127, Int.negSucc 387565935,
    Int.ofNat 53860737, Int.negSucc 3170018, Int.ofNat 2620368, Int.negSucc 2312663, Int.negSucc 1634912, Int.negSucc 55916, Int.ofNat 5932, Int.ofNat 3029951,
    Int.negSucc 1125633, Int.negSucc 1905088, Int.ofNat 2374708, Int.negSucc 1011394, Int.negSucc 1370646, Int.ofNat 1768038, Int.negSucc 108028, Int.negSucc 679511,
    Int.ofNat 280142, Int.ofNat 1148, Int.ofNat 74882, Int.negSucc 7766, Int.negSucc 227650, Int.negSucc 32718, Int.ofNat 527632, Int.ofNat 220742,
    Int.negSucc 1078998, Int.negSucc 821988, Int.ofNat 501980, Int.ofNat 9415399, Int.negSucc 29621062, Int.ofNat 71813480, Int.ofNat 962277, Int.negSucc 846554463,
    Int.ofNat 2974613728, Int.negSucc 4248742647, Int.negSucc 442211552, Int.ofNat 12539305506, Int.negSucc 22827741691, Int.ofNat 17992377985, Int.ofNat 2498626003, Int.negSucc 21911338047
],
  [
    Int.ofNat 1499304597837, Int.negSucc 234100037771, Int.negSucc 3356073041876, Int.ofNat 2007792664135, Int.ofNat 1735909539077, Int.negSucc 2570095561672, Int.ofNat 622129492542, Int.ofNat 811725814565,
    Int.negSucc 678005004861, Int.ofNat 97457139115, Int.ofNat 137511961793, Int.negSucc 104026396386, Int.ofNat 37936642619, Int.negSucc 8643336342, Int.ofNat 1284150544, Int.negSucc 111205222,
    Int.ofNat 1516792, Int.negSucc 530990, Int.negSucc 1853966, Int.ofNat 1775358, Int.ofNat 1501694, Int.ofNat 214433, Int.ofNat 60861, Int.negSucc 2943132,
    Int.ofNat 883219, Int.ofNat 2066883, Int.negSucc 2315763, Int.ofNat 678599, Int.ofNat 1556018, Int.negSucc 1513281, Int.negSucc 116695, Int.ofNat 544658,
    Int.negSucc 139226, Int.ofNat 94331, Int.negSucc 93190, Int.negSucc 134686, Int.ofNat 37323, Int.ofNat 325233, Int.ofNat 72541, Int.negSucc 680148,
    Int.negSucc 317571, Int.ofNat 902282, Int.ofNat 961379, Int.ofNat 2192570, Int.negSucc 18193603, Int.ofNat 58480999, Int.negSucc 128544377, Int.negSucc 1342150,
    Int.ofNat 943162495, Int.negSucc 2694828361, Int.ofNat 3148150774, Int.ofNat 466791673, Int.negSucc 6954623423, Int.ofNat 10295560508, Int.negSucc 6626745194, Int.ofNat 293659430
],
  [
    Int.ofNat 4562083911070, Int.negSucc 4859889738615, Int.negSucc 2692570704390, Int.ofNat 5391955630943, Int.negSucc 2633825711812, Int.negSucc 448104749679, Int.ofNat 995163795203, Int.negSucc 212956261852,
    Int.negSucc 236534869537, Int.ofNat 166634384534, Int.negSucc 15952430011, Int.negSucc 30611437332, Int.ofNat 20114000242, Int.negSucc 6799568345, Int.ofNat 1498712837, Int.negSucc 226879412,
    Int.ofNat 22924594, Int.negSucc 1616671, Int.negSucc 59268, Int.ofNat 123263, Int.ofNat 270147, Int.ofNat 96049, Int.ofNat 53526, Int.negSucc 542122,
    Int.ofNat 41935, Int.ofNat 497130, Int.negSucc 438361, Int.negSucc 23442, Int.ofNat 405560, Int.negSucc 185352, Int.negSucc 118127, Int.ofNat 42883,
    Int.ofNat 21804, Int.ofNat 64828, Int.negSucc 22362, Int.negSucc 78452, Int.negSucc 68370, Int.ofNat 160811, Int.ofNat 251993, Int.negSucc 285043,
    Int.negSucc 606041, Int.ofNat 169595, Int.ofNat 732821, Int.ofNat 5001244, Int.negSucc 22064136, Int.ofNat 61602129, Int.negSucc 71870817, Int.negSucc 339303251,
    Int.ofNat 1719605398, Int.negSucc 3213764930, Int.ofNat 1593320410, Int.ofNat 5275087060, Int.negSucc 13035421153, Int.ofNat 12979889692, Int.negSucc 2724186639, Int.negSucc 8598046658
],
  [
    Int.ofNat 8871697799616, Int.negSucc 11937756886471, Int.negSucc 727385893298, Int.ofNat 10055189482855, Int.negSucc 9868347823983, Int.ofNat 3549368671922, Int.ofNat 1396585643726, Int.negSucc 2022796434787,
    Int.ofNat 635377070265, Int.ofNat 246008456481, Int.negSucc 291415592517, Int.ofNat 111896545343, Int.negSucc 18037619058, Int.negSucc 1530292529, Int.ofNat 1470240294, Int.negSucc 374360821,
    Int.ofNat 55551805, Int.negSucc 3155799, Int.ofNat 3193588, Int.negSucc 2857385, Int.negSucc 2073007, Int.negSucc 118993, Int.ofNat 876, Int.ofNat 3895553,
    Int.negSucc 1408767, Int.negSucc 2494988, Int.ofNat 3054044, Int.negSucc 1230341, Int.negSucc 1809017, Int.ofNat 2227220, Int.negSucc 87997, Int.negSucc 853648,
    Int.ofNat 326486, Int.negSucc 16397, Int.ofNat 104233, Int.ofNat 31637, Int.negSucc 252483, Int.negSucc 137957, Int.ofNat 538011, Int.ofNat 442163,
    Int.negSucc 1034830, Int.negSucc 1142230, Int.ofNat 236885, Int.ofNat 9117376, Int.negSucc 25136249, Int.ofNat 56462850, Int.ofNat 40725343, Int.negSucc 878762071,
    Int.ofNat 2797907704, Int.negSucc 3579623433, Int.negSucc 1433210517, Int.ofNat 12881168682, Int.negSucc 21564219111, Int.ofNat 15515536632, Int.ofNat 4624475484, Int.negSucc 22824295019
],
  [
    Int.ofNat 1487804194052, Int.negSucc 1005408094888, Int.negSucc 1928703880728, Int.ofNat 1858604019019, Int.ofNat 247080997410, Int.negSucc 1176089591640, Int.ofNat 449883316750, Int.ofNat 305421734734,
    Int.negSucc 332286833677, Int.ofNat 72442474570, Int.ofNat 55512880899, Int.negSucc 49938902173, Int.ofNat 19878964744, Int.negSucc 4942210562, Int.ofNat 825325081, Int.negSucc 89567954,
    Int.ofNat 4910767, Int.negSucc 529210, Int.negSucc 812156, Int.ofNat 799283, Int.ofNat 686830, Int.ofNat 112284, Int.ofNat 38872, Int.negSucc 1388716,
    Int.ofNat 403421, Int.ofNat 985476, Int.negSucc 1088548, Int.ofNat 302519, Int.ofNat 747621, Int.negSucc 694404, Int.negSucc 78943, Int.ofNat 239575,
    Int.negSucc 47369, Int.ofNat 56606, Int.negSucc 43809, Int.negSucc 70671, Int.negSucc 10240, Int.ofNat 159370, Int.ofNat 101720, Int.negSucc 319716,
    Int.negSucc 272132, Int.ofNat 366232, Int.ofNat 545217, Int.ofNat 1892868, Int.negSucc 11432076, Int.ofNat 34697299, Int.negSucc 63183057, Int.negSucc 71443288,
    Int.ofNat 713283546, Int.negSucc 1681610019, Int.ofNat 1510033778, Int.ofNat 1285126364, Int.negSucc 5344930457, Int.ofNat 6594443866, Int.negSucc 3086459893, Int.negSucc 1647829323
],
  [
    Int.ofNat 425022667752, Int.ofNat 760498484807, Int.negSucc 2450472686288, Int.ofNat 712267453380, Int.ofNat 2070218468338, Int.negSucc 2198451981497, Int.ofNat 355498346878, Int.ofNat 764965541735,
    Int.negSucc 556413840939, Int.ofNat 53594229159, Int.ofNat 125549753077, Int.negSucc 86483314940, Int.ofNat 29756212576, Int.negSucc 6337766215, Int.ofNat 844200947, Int.negSucc 53739583,
    Int.negSucc 3222384, Int.negSucc 142507, Int.negSucc 1619079, Int.ofNat 1519373, Int.ofNat 1299173, Int.ofNat 150095, Int.ofNat 69404, Int.negSucc 2468875,
    Int.ofNat 714289, Int.ofNat 1747449, Int.negSucc 1949856, Int.ofNat 569270, Int.ofNat 1318644, Int.negSucc 1273075, Int.negSucc 88874, Int.ofNat 447894,
    Int.negSucc 134411, Int.ofNat 84864, Int.negSucc 70365, Int.negSucc 89490, Int.ofNat 40171, Int.ofNat 204236, Int.ofNat 16610, Int.negSucc 453754,
    Int.negSucc 124950, Int.ofNat 643365, Int.ofNat 593658, Int.ofNat 628892, Int.negSucc 9280651, Int.ofNat 31879151, Int.negSucc 84149479, Int.ofNat 73609343,
    Int.ofNat 355140905, Int.negSucc 1388364598, Int.ofNat 2096886898, Int.negSucc 795970155, Int.negSucc 2544781289, Int.ofNat 5162138083, Int.negSucc 4575154401, Int.ofNat 2147056399
]
]

private def cd_HH_l3b_c5_fst_p1 : List (List Int) := [
  [
    Int.ofNat 6262755260236, Int.negSucc 8765694094404, Int.ofNat 100239384993, Int.ofNat 7039688187857, Int.negSucc 7612409874384, Int.ofNat 3107259641567, Int.ofNat 912648394620, Int.negSucc 1646920881047,
    Int.ofNat 597580035375, Int.ofNat 163084643779, Int.negSucc 241181953504, Int.ofNat 102330265441, Int.negSucc 20513674503, Int.ofNat 511395821, Int.ofNat 841261049, Int.negSucc 255161518,
    Int.ofNat 40705673, Int.negSucc 2223591, Int.ofNat 2717608, Int.negSucc 2463213, Int.negSucc 1804473, Int.negSucc 142151, Int.ofNat 7738, Int.ofNat 3450411,
    Int.negSucc 1243761, Int.negSucc 2224265, Int.ofNat 2702306, Int.negSucc 1057437, Int.negSucc 1617040, Int.ofNat 1950534, Int.negSucc 51078, Int.negSucc 752674,
    Int.ofNat 265817, Int.negSucc 19110, Int.ofNat 100136, Int.ofNat 59364, Int.negSucc 202473, Int.negSucc 202743, Int.ofNat 392904, Int.ofNat 527566,
    Int.negSucc 686469, Int.negSucc 1116476, Int.negSucc 86618, Int.ofNat 6100481, Int.negSucc 13245679, Int.ofNat 24641229, Int.ofNat 66943896, Int.negSucc 645977975,
    Int.ofNat 1786742540, Int.negSucc 1857435959, Int.negSucc 1961393680, Int.ofNat 9343910140, Int.negSucc 13868034703, Int.ofNat 8465658201, Int.ofNat 5282245798, Int.negSucc 16840833370
],
  [
    Int.ofNat 612479966181, Int.negSucc 1023910944296, Int.ofNat 311995433079, Int.ofNat 659509041410, Int.negSucc 1062539922041, Int.ofNat 600311146525, Int.ofNat 52976748704, Int.negSucc 268846740639,
    Int.ofNat 131933182856, Int.ofNat 10638986858, Int.negSucc 41000911865, Int.ofNat 21486026067, Int.negSucc 5834730516, Int.ofNat 833500195, Int.negSucc 14507500, Int.negSucc 20467854,
    Int.ofNat 4701187, Int.negSucc 219899, Int.ofNat 468378, Int.negSucc 417825, Int.negSucc 349223, Int.negSucc 35007, Int.ofNat 8066, Int.ofNat 611369,
    Int.negSucc 202370, Int.negSucc 419684, Int.ofNat 489987, Int.negSucc 159339, Int.negSucc 306997, Int.ofNat 343631, Int.negSucc 12594, Int.negSucc 145446,
    Int.ofNat 58301, Int.ofNat 1686, Int.ofNat 22253, Int.ofNat 25258, Int.negSucc 56192, Int.negSucc 84500, Int.ofNat 89316, Int.ofNat 193081,
    Int.negSucc 93109, Int.negSucc 344362, Int.negSucc 125457, Int.ofNat 507433, Int.ofNat 1517209, Int.negSucc 7599667, Int.ofNat 33299192, Int.negSucc 90528859,
    Int.ofNat 76631157, Int.ofNat 239645000, Int.negSucc 865893243, Int.ofNat 1241421868, Int.negSucc 685579087, Int.negSucc 673798407, Int.ofNat 1900096485, Int.negSucc 2334917385
],
  [
    Int.negSucc 4551241653775, Int.ofNat 6905013518864, Int.negSucc 1042517758679, Int.negSucc 5023297333698, Int.ofNat 6552862639379, Int.negSucc 3208878064562, Int.negSucc 547369165363, Int.ofNat 1542821581716,
    Int.negSucc 669865805075, Int.negSucc 101716953642, Int.ofNat 231265894900, Int.negSucc 111231027979, Int.ofNat 27198851495, Int.negSucc 2886250276, Int.negSucc 300793534, Int.ofNat 171078463,
    Int.negSucc 31958146, Int.ofNat 1627516, Int.negSucc 2678584, Int.ofNat 2436101, Int.ofNat 1893631, Int.ofNat 139201, Int.ofNat 65181, Int.negSucc 3569093,
    Int.ofNat 1156588, Int.ofNat 2398521, Int.negSucc 2805766, Int.ofNat 992193, Int.ofNat 1777412, Int.negSucc 1943507, Int.negSucc 21204, Int.ofNat 701506,
    Int.negSucc 249962, Int.ofNat 75709, Int.negSucc 91102, Int.negSucc 56016, Int.ofNat 136804, Int.ofNat 139443, Int.negSucc 247409, Int.negSucc 398241,
    Int.ofNat 484057, Int.ofNat 827537, Int.ofNat 125917, Int.negSucc 4789498, Int.ofNat 10751661, Int.negSucc 20459388, Int.negSucc 51940791, Int.ofNat 514158562,
    Int.negSucc 1431169181, Int.ofNat 1506604129, Int.ofNat 1522772068, Int.negSucc 7426429719, Int.ofNat 11078122864, Int.negSucc 6783906619, Int.negSucc 4232580283, Int.ofNat 13518280217
],
  [
    Int.ofNat 996776017273, Int.negSucc 2030231007065, Int.ofNat 1167296162931, Int.ofNat 1010652314798, Int.negSucc 2423667589734, Int.ofNat 1623271925915, Int.ofNat 7882558603, Int.negSucc 672928984207,
    Int.ofNat 374721882159, Int.ofNat 6119707376, Int.negSucc 104922085518, Int.ofNat 60073438811, Int.negSucc 17861368363, Int.ofNat 3067397156, Int.negSucc 234970367, Int.negSucc 23519981,
    Int.ofNat 9273706, Int.negSucc 344820, Int.ofNat 1304223, Int.negSucc 1234286, Int.negSucc 924316, Int.negSucc 135336, Int.ofNat 19243, Int.ofNat 1868965,
    Int.negSucc 675741, Int.negSucc 1220744, Int.ofNat 1458264, Int.negSucc 528714, Int.negSucc 892217, Int.ofNat 1025786, Int.ofNat 10753, Int.negSucc 406257,
    Int.ofNat 107901, Int.negSucc 14562, Int.ofNat 67171, Int.ofNat 81545, Int.negSucc 79483, Int.negSucc 239600, Int.ofNat 88631, Int.ofNat 505695,
    Int.negSucc 21320, Int.negSucc 783763, Int.negSucc 510217, Int.ofNat 285717, Int.ofNat 6788946, Int.negSucc 26078427, Int.ofNat 85312845, Int.negSucc 150015720,
    Int.negSucc 94064594, Int.ofNat 1027736214, Int.negSucc 2167123130, Int.ofNat 1934554106, Int.ofNat 518584934, Int.negSucc 3574433725, Int.ofNat 4773043501, Int.negSucc 4025198973
],
  [
    Int.negSucc 1593005435349, Int.ofNat 580338570156, Int.ofNat 2964702489018, Int.negSucc 2076063642052, Int.negSucc 1211508232958, Int.ofNat 2141526514985, Int.negSucc 589449937252, Int.negSucc 647931005666,
    Int.ofNat 574454673259, Int.negSucc 93260109025, Int.negSucc 111333557775, Int.ofNat 87656675933, Int.negSucc 32684933990, Int.ofNat 7624368997, Int.negSucc 1171833496, Int.ofNat 109254982,
    Int.negSucc 3098079, Int.ofNat 564158, Int.ofNat 1501093, Int.negSucc 1429931, Int.negSucc 1244937, Int.negSucc 190671, Int.negSucc 25488, Int.ofNat 2381979,
    Int.negSucc 717558, Int.negSucc 1687010, Int.ofNat 1886139, Int.negSucc 531171, Int.negSucc 1265682, Int.ofNat 1235243, Int.ofNat 77313, Int.negSucc 471366,
    Int.ofNat 130041, Int.negSucc 59051, Int.ofNat 84316, Int.ofNat 131464, Int.negSucc 68911, Int.negSucc 345877, Int.negSucc 8648, Int.ofNat 718207,
    Int.ofNat 267104, Int.negSucc 991281, Int.negSucc 935645, Int.negSucc 2364047, Int.ofNat 19804603, Int.negSucc 63672200, Int.ofNat 137380400, Int.ofNat 11664931,
    Int.negSucc 1042787759, Int.ofNat 2931431922, Int.negSucc 3367239650, Int.negSucc 627853738, Int.ofNat 7664732955, Int.negSucc 11144253437, Int.ofNat 6936986629, Int.ofNat 86847281
],
  [
    Int.negSucc 9556677961456, Int.ofNat 12516058359763, Int.ofNat 1406172239629, Int.negSucc 10891040914902, Int.ofNat 9974874872277, Int.negSucc 3212871935061, Int.negSucc 1578903492075, Int.ofNat 1956863035348,
    Int.negSucc 533140424843, Int.negSucc 275819688131, Int.ofNat 277977866762, Int.negSucc 96869638741, Int.ofNat 11539102306, Int.ofNat 3263011389, Int.negSucc 1783219095, Int.ofNat 412519224,
    Int.negSucc 58349911, Int.ofNat 3404068, Int.negSucc 2989568, Int.ofNat 2654502, Int.ofNat 1894295, Int.ofNat 61240, Int.ofNat 33875, Int.negSucc 3549086,
    Int.ofNat 1269364, Int.ofNat 2260160, Int.negSucc 2775998, Int.ofNat 1152143, Int.ofNat 1642343, Int.negSucc 2030769, Int.ofNat 80269, Int.ofNat 745868,
    Int.negSucc 300091, Int.ofNat 32128, Int.negSucc 79234, Int.ofNat 17870, Int.ofNat 207166, Int.negSucc 21979, Int.negSucc 501635, Int.negSucc 126424,
    Int.ofNat 1123876, Int.ofNat 691389, Int.negSucc 600958, Int.negSucc 10334077, Int.ofNat 34641965, Int.negSucc 86584661, Int.ofNat 19765178, Int.ofNat 905974271,
    Int.negSucc 3334079313, Int.ofNat 4981688919, Int.negSucc 43445899, Int.negSucc 13470608678, Int.ofNat 25507121905, Int.negSucc 20841317247, Int.negSucc 1714883093, Int.ofNat 23530418760
],
  [
    Int.negSucc 5681331455922, Int.ofNat 6617350181879, Int.ofNat 2328461518049, Int.negSucc 6616838543385, Int.ofNat 4358661056651, Int.negSucc 446901107513, Int.negSucc 1116618929897, Int.ofNat 630770776093,
    Int.ofNat 45479358035, Int.negSucc 189641761962, Int.ofNat 78981062173, Int.negSucc 819962282, Int.negSucc 12062953802, Int.ofNat 5810744655, Int.negSucc 1538270733, Int.ofNat 267384194,
    Int.negSucc 31051910, Int.ofNat 2034304, Int.negSucc 637561, Int.ofNat 472455, Int.ofNat 293810, Int.negSucc 102251, Int.ofNat 23349, Int.negSucc 364699,
    Int.ofNat 139746, Int.ofNat 193082, Int.negSucc 295176, Int.ofNat 210880, Int.ofNat 127758, Int.negSucc 274746, Int.ofNat 89149, Int.ofNat 88676,
    Int.negSucc 102419, Int.negSucc 11161, Int.ofNat 14575, Int.ofNat 93442, Int.ofNat 87619, Int.negSucc 236115, Int.negSucc 304726, Int.ofNat 379024,
    Int.ofNat 799857, Int.negSucc 220766, Int.negSucc 932520, Int.negSucc 6886961, Int.ofNat 29972937, Int.negSucc 83038996, Int.ofNat 91236059, Int.ofNat 485637230,
    Int.negSucc 2376095760, Int.ofNat 4357018507, Int.negSucc 1998255207, Int.negSucc 7502970525, Int.ofNat 18014597922, Int.negSucc 17609905914, Int.ofNat 3230564477, Int.ofNat 12421787349
],
  [
    Int.negSucc 4072358834859, Int.ofNat 2907145448569, Int.ofNat 4997971650922, Int.negSucc 5060728119698, Int.negSucc 380133152693, Int.ofNat 2943750095988, Int.negSucc 1198228196769, Int.negSucc 735568145615,
    Int.ofNat 841389521440, Int.negSucc 193610602128, Int.negSucc 135614980730, Int.ofNat 125972573063, Int.negSucc 50842585205, Int.ofNat 12797933501, Int.negSucc 2168938978, Int.ofNat 241013965,
    Int.negSucc 14166626, Int.ofNat 1447425, Int.ofNat 1971754, Int.negSucc 1924573, Int.negSucc 1708905, Int.negSucc 296871, Int.negSucc 53665, Int.ofNat 3351991,
    Int.negSucc 980676, Int.negSucc 2399670, Int.ofNat 2647306, Int.negSucc 704239, Int.negSucc 1812332, Int.ofNat 1696389, Int.ofNat 158881, Int.negSucc 630552,
    Int.ofNat 145342, Int.negSucc 106649, Int.ofNat 120146, Int.ofNat 205664, Int.negSucc 42365, Int.negSucc 517194, Int.negSucc 153520, Int.ofNat 1042777,
    Int.ofNat 652833, Int.negSucc 1315345, Int.negSucc 1555252, Int.negSucc 5377243, Int.ofNat 35318837, Int.negSucc 108943056, Int.ofNat 205913197, Int.ofNat 177693284,
    Int.negSucc 2127988064, Int.ofNat 5201849984, Int.negSucc 4963344287, Int.negSucc 3327782336, Int.ofNat 15843513702, Int.negSucc 20166174827, Int.ofNat 9997249719, Int.ofNat 4202707679
]
]

private def cd_HH_l3b_c5_fst_p2 : List (List Int) := [
  [
    Int.negSucc 12207533123104, Int.ofNat 14917382555428, Int.ofNat 3736864190690, Int.negSucc 14097265965507, Int.ofNat 10698777096223, Int.negSucc 2201249053162, Int.negSucc 2248753175420, Int.ofNat 1807264516091,
    Int.negSucc 209540853562, Int.negSucc 385936556241, Int.ofNat 243015171987, Int.negSucc 49957577242, Int.negSucc 9859159633, Int.ofNat 9200744202, Int.negSucc 2899460878, Int.ofNat 555705908,
    Int.negSucc 69808259, Int.ofNat 4339098, Int.negSucc 2401210, Int.ofNat 2071344, Int.ofNat 1291750, Int.negSucc 40961, Int.negSucc 19140, Int.negSucc 2414034,
    Int.ofNat 1011668, Int.ofNat 1386357, Int.negSucc 1869919, Int.ofNat 978780, Int.ofNat 965775, Int.negSucc 1496550, Int.ofNat 172328, Int.ofNat 567627,
    Int.negSucc 260624, Int.negSucc 31146, Int.negSucc 42835, Int.ofNat 92094, Int.ofNat 223512, Int.negSucc 183908, Int.negSucc 632404, Int.ofNat 196354,
    Int.ofNat 1484715, Int.ofNat 352543, Int.negSucc 1204609, Int.negSucc 13266304, Int.ofNat 50098355, Int.negSucc 132050420, Int.ofNat 90506051, Int.ofNat 1061896641,
    Int.negSucc 4399410064, Int.ofNat 7247042740, Int.negSucc 1700573583, Int.negSucc 16022362564, Int.ofNat 33521055698, Int.negSucc 29809626323, Int.ofNat 1471507093, Int.ofNat 27396844622
],
  [
    Int.negSucc 10116449431927, Int.ofNat 12673478332005, Int.ofNat 2532131603411, Int.negSucc 11628340263960, Int.ofNat 9460417033565, Int.negSucc 2378127219710, Int.negSucc 1795691581637, Int.ofNat 1699073728799,
    Int.negSucc 311012812576, Int.negSucc 309861261922, Int.ofNat 233904951221, Int.negSucc 62841359878, Int.negSucc 1017878230, Int.ofNat 6160921048, Int.negSucc 2222021783, Int.ofNat 452157696,
    Int.negSucc 59209336, Int.ofNat 3610578, Int.negSucc 2353311, Int.ofNat 2015140, Int.ofNat 1417759, Int.negSucc 26086, Int.ofNat 17272, Int.negSucc 2489147,
    Int.ofNat 910408, Int.ofNat 1556256, Int.negSucc 1960700, Int.ofNat 874386, Int.ofNat 1116111, Int.negSucc 1486229, Int.ofNat 133315, Int.ofNat 557734,
    Int.negSucc 276370, Int.negSucc 3820, Int.negSucc 45364, Int.ofNat 65963, Int.ofNat 224725, Int.negSucc 131154, Int.negSucc 584185, Int.ofNat 84690,
    Int.ofNat 1308439, Int.ofNat 459276, Int.negSucc 971671, Int.negSucc 11328798, Int.ofNat 40964213, Int.negSucc 105938759, Int.ofNat 57735607, Int.ofNat 932997408,
    Int.negSucc 3707408107, Int.ofNat 5912329003, Int.negSucc 954741792, Int.negSucc 14019342123, Int.ofNat 28311910145, Int.negSucc 24500946518, Int.ofNat 236692833, Int.ofNat 24051129554
],
  [
    Int.negSucc 3870246647838, Int.ofNat 2756355957848, Int.ofNat 4761664272035, Int.negSucc 4810581084430, Int.negSucc 373682604706, Int.ofNat 2809042545954, Int.negSucc 1140001820508, Int.negSucc 703285648036,
    Int.ofNat 802413653416, Int.negSucc 184131460353, Int.negSucc 129598085620, Int.ofNat 120177276682, Int.negSucc 48469970874, Int.ofNat 12193396637, Int.negSucc 2065070633, Int.ofNat 229219755,
    Int.negSucc 13420315, Int.ofNat 1376724, Int.ofNat 1899990, Int.negSucc 1864781, Int.negSucc 1633083, Int.negSucc 281190, Int.negSucc 66390, Int.ofNat 3252081,
    Int.negSucc 950994, Int.negSucc 2318787, Int.ofNat 2559690, Int.negSucc 692945, Int.negSucc 1754306, Int.ofNat 1636819, Int.ofNat 168331, Int.negSucc 591463,
    Int.ofNat 126386, Int.negSucc 115117, Int.ofNat 111664, Int.ofNat 188287, Int.negSucc 12813, Int.negSucc 456581, Int.negSucc 191935, Int.ofNat 916431,
    Int.ofNat 653223, Int.negSucc 1115361, Int.negSucc 1438910, Int.negSucc 5047852, Int.ofNat 31912355, Int.negSucc 97713602, Int.ofNat 181162268, Int.ofNat 180167091,
    Int.negSucc 1956861673, Int.ofNat 4696916052, Int.negSucc 4350527592, Int.negSucc 3293872209, Int.ofNat 14608598199, Int.negSucc 18294603853, Int.ofNat 8791521376, Int.ofNat 4238321046
],
  [
    Int.negSucc 8239590075398, Int.ofNat 9427320024300, Int.ofNat 3684938613936, Int.negSucc 9626105478780, Int.ofNat 5997252562248, Int.negSucc 345657508829, Int.negSucc 1656812927092, Int.ofNat 804999455775,
    Int.ofNat 141082463448, Int.negSucc 280659104380, Int.ofNat 96895635705, Int.ofNat 10481875371, Int.negSucc 21391908747, Int.ofNat 9225275623, Int.negSucc 2329426351, Int.ofNat 392305329,
    Int.negSucc 44285335, Int.ofNat 2919876, Int.negSucc 780125, Int.ofNat 623774, Int.ofNat 189270, Int.negSucc 90034, Int.negSucc 60656, Int.negSucc 379372,
    Int.ofNat 344705, Int.ofNat 34773, Int.negSucc 269206, Int.ofNat 382591, Int.negSucc 31620, Int.negSucc 368713, Int.ofNat 161120, Int.ofNat 163932,
    Int.negSucc 99371, Int.negSucc 69604, Int.ofNat 2753, Int.ofNat 97733, Int.ofNat 128047, Int.negSucc 196430, Int.negSucc 421147, Int.ofNat 309835,
    Int.ofNat 1014885, Int.negSucc 31970, Int.negSucc 1027636, Int.negSucc 8859069, Int.ofNat 36321578, Int.negSucc 98875694, Int.ofNat 94022560, Int.ofNat 656163768,
    Int.negSucc 2996524507, Int.ofNat 5274543244, Int.negSucc 1984018460, Int.negSucc 10032583751, Int.ofNat 22764293311, Int.negSucc 21467581907, Int.ofNat 2885604466, Int.ofNat 16816475262
],
  [
    Int.negSucc 8651228129941, Int.ofNat 11651235335428, Int.ofNat 690900801807, Int.negSucc 9803513043266, Int.ofNat 9642471385438, Int.negSucc 3479262699732, Int.negSucc 1359617723007, Int.ofNat 1979084733667,
    Int.negSucc 624088543087, Int.negSucc 239547040650, Int.ofNat 285222844463, Int.negSucc 109811724905, Int.ofNat 17821995729, Int.ofNat 1444593608, Int.negSucc 1427817317, Int.ofNat 364785020,
    Int.negSucc 54212640, Int.ofNat 3078919, Int.negSucc 3120281, Int.ofNat 2786355, Int.ofNat 2034026, Int.ofNat 114430, Int.negSucc 368, Int.negSucc 3798636,
    Int.ofNat 1366252, Int.ofNat 2440643, Int.negSucc 2981779, Int.ofNat 1193284, Int.ofNat 1770403, Int.negSucc 2172188, Int.ofNat 88293, Int.ofNat 834562,
    Int.negSucc 323683, Int.ofNat 15235, Int.negSucc 101752, Int.negSucc 31319, Int.ofNat 252822, Int.ofNat 137541, Int.negSucc 536371, Int.negSucc 440629,
    Int.ofNat 1022508, Int.ofNat 1136278, Int.negSucc 232986, Int.negSucc 8921558, Int.ofNat 24385579, Int.negSucc 54465590, Int.negSucc 41877002, Int.ofNat 861965032,
    Int.negSucc 2730537195, Int.ofNat 3470909804, Int.ofNat 1454260872, Int.negSucc 12631720215, Int.ofNat 21054748532, Int.negSucc 15075618478, Int.negSucc 4620187598, Int.ofNat 22375161163
],
  [
    Int.ofNat 3369778301975, Int.negSucc 4926905711454, Int.ofNat 435230869878, Int.ofNat 3751651679526, Int.negSucc 4497490633673, Int.ofNat 2045491987359, Int.ofNat 445865723035, Int.negSucc 1022264091272,
    Int.ofNat 414009158716, Int.ofNat 81315469769, Int.negSucc 151871903438, Int.ofNat 69580319326, Int.negSucc 15875095131, Int.ofNat 1264372643, Int.ofNat 330468494, Int.negSucc 131646234,
    Int.ofNat 22855059, Int.negSucc 1191401, Int.ofNat 1782892, Int.negSucc 1654786, Int.negSucc 1186287, Int.negSucc 110255, Int.negSucc 18190, Int.ofNat 2391826,
    Int.negSucc 854342, Int.negSucc 1537847, Int.ofNat 1856161, Int.negSucc 725684, Int.negSucc 1126985, Int.ofNat 1318848, Int.ofNat 10225, Int.negSucc 480516,
    Int.ofNat 141805, Int.negSucc 39035, Int.ofNat 65357, Int.ofNat 41465, Int.negSucc 73243, Int.negSucc 110237, Int.ofNat 134805, Int.ofNat 279546,
    Int.negSucc 280986, Int.negSucc 543724, Int.negSucc 131190, Int.ofNat 3179005, Int.negSucc 7358224, Int.ofNat 14500824, Int.ofNat 32800857, Int.negSucc 341425252,
    Int.ofNat 961854057, Int.negSucc 1035356937, Int.negSucc 965236854, Int.ofNat 4923433730, Int.negSucc 7422034585, Int.ofNat 4601529933, Int.ofNat 2774617050, Int.negSucc 9029435479
],
  [
    Int.ofNat 685909343101, Int.negSucc 1698423280818, Int.ofNat 1349780924931, Int.ofNat 643000252034, Int.negSucc 2243026587963, Int.ofNat 1653309446479, Int.negSucc 60361041086, Int.negSucc 657995741690,
    Int.ofNat 390888213486, Int.negSucc 5494213559, Int.negSucc 103648938671, Int.ofNat 62085366374, Int.negSucc 19212944315, Int.ofNat 3527483504, Int.negSucc 336591107, Int.negSucc 8134248,
    Int.ofNat 7721657, Int.negSucc 268244, Int.ofNat 1227843, Int.negSucc 1091177, Int.negSucc 1013444, Int.negSucc 47828, Int.negSucc 99949, Int.ofNat 1732067,
    Int.negSucc 406877, Int.negSucc 1290009, Int.ofNat 1390968, Int.negSucc 360931, Int.negSucc 987678, Int.ofNat 882000, Int.ofNat 59683, Int.negSucc 283878,
    Int.ofNat 130044, Int.negSucc 81847, Int.ofNat 32827, Int.ofNat 21240, Int.negSucc 39507, Int.negSucc 11943, Int.ofNat 50978, Int.ofNat 96801,
    Int.negSucc 132296, Int.negSucc 218087, Int.negSucc 48283, Int.ofNat 1369118, Int.negSucc 2985262, Int.ofNat 5275893, Int.ofNat 17738825, Int.negSucc 155100457,
    Int.ofNat 416820388, Int.negSucc 411707990, Int.negSucc 510131904, Int.ofNat 2234325129, Int.negSucc 3229406984, Int.ofNat 1869667189, Int.ofNat 1410805513, Int.negSucc 4120435359
],
  [
    Int.ofNat 3105116645638, Int.negSucc 1828754396225, Int.negSucc 4514159724255, Int.ofNat 3925885526306, Int.ofNat 1030189885972, Int.negSucc 2934165230189, Int.ofNat 997701927375, Int.ofNat 811775757988,
    Int.negSucc 812427552626, Int.ofNat 159822143503, Int.ofNat 144009543208, Int.negSucc 122788157033, Int.ofNat 47680867914, Int.negSucc 11581994890, Int.ofNat 1879042357, Int.negSucc 194190035,
    Int.ofNat 9088966, Int.negSucc 1098621, Int.negSucc 2012451, Int.ofNat 1936963, Int.ofNat 1715143, Int.ofNat 265077, Int.ofNat 68409, Int.negSucc 3312955,
    Int.ofNat 954833, Int.ofNat 2373905, Int.negSucc 2619632, Int.ofNat 706561, Int.ofNat 1794249, Int.negSucc 1682774, Int.negSucc 147597, Int.ofNat 614783,
    Int.negSucc 157046, Int.ofNat 109880, Int.negSucc 111168, Int.negSucc 179105, Int.ofNat 46840, Int.ofNat 441007, Int.ofNat 112771, Int.negSucc 907762,
    Int.negSucc 506605, Int.ofNat 1173966, Int.ofNat 1321434, Int.ofNat 4057906, Int.negSucc 28584692, Int.ofNat 89406903, Int.negSucc 177869411, Int.negSucc 98976280,
    Int.ofNat 1646264644, Int.negSucc 4218402187, Int.ofNat 4313403702, Int.ofNat 2069310288, Int.negSucc 12217980726, Int.ofNat 16268032428, Int.negSucc 8813556627, Int.negSucc 2194599143
]
]

private def cd_HH_l3b_c5_fst_p3 : List (List Int) := [
  [
    Int.ofNat 5521468376938, Int.negSucc 6304812110308, Int.negSucc 2492084897837, Int.ofNat 6452703845917, Int.negSucc 3994886005399, Int.ofNat 209435195348, Int.ofNat 1112861466620, Int.negSucc 531326173196,
    Int.negSucc 99993773255, Int.ofNat 188402749965, Int.negSucc 63588297089, Int.negSucc 7896961769, Int.ofNat 14624803069, Int.negSucc 6241164700, Int.ofNat 1568355849, Int.negSucc 263267696,
    Int.ofNat 29645291, Int.negSucc 1973755, Int.ofNat 482954, Int.negSucc 352128, Int.negSucc 155772, Int.ofNat 115895, Int.negSucc 40783, Int.ofNat 197880,
    Int.negSucc 91589, Int.negSucc 60747, Int.ofNat 147672, Int.negSucc 183335, Int.negSucc 33596, Int.ofNat 169306, Int.negSucc 65774, Int.negSucc 23754,
    Int.ofNat 63310, Int.negSucc 3417, Int.negSucc 25867, Int.negSucc 111829, Int.negSucc 32481, Int.ofNat 308921, Int.ofNat 215424, Int.negSucc 541572,
    Int.negSucc 726144, Int.ofNat 513413, Int.ofNat 1027881, Int.ofNat 6803242, Int.negSucc 32692933, Int.ofNat 93379650, Int.negSucc 121891528, Int.negSucc 440015104,
    Int.ofNat 2437845116, Int.negSucc 4767699766, Int.ofNat 2780105358, Int.ofNat 6909077513, Int.negSucc 18383738938, Int.ofNat 19002823188, Int.negSucc 4823003642, Int.negSucc 11304002241
],
  [
    Int.ofNat 19536508553663, Int.negSucc 24175389541478, Int.negSucc 5432588255692, Int.ofNat 22508486994030, Int.negSucc 17698563275018, Int.ofNat 4059845090786, Int.ofNat 3533390119050, Int.negSucc 3087697620524,
    Int.ofNat 468391092242, Int.ofNat 608172180918, Int.negSucc 420552219927, Int.ofNat 100777377275, Int.ofNat 8834799683, Int.negSucc 13304003579, Int.ofNat 4464679148, Int.negSucc 881176823,
    Int.ofNat 113025442, Int.negSucc 6932912, Int.ofNat 4253975, Int.negSucc 3716237, Int.negSucc 2349356, Int.negSucc 14183, Int.ofNat 88897, Int.ofNat 4462305,
    Int.negSucc 1894454, Int.negSucc 2582323, Int.ofNat 3460513, Int.negSucc 1751922, Int.negSucc 1796249, Int.ofNat 2750501, Int.negSucc 300138, Int.negSucc 1090182,
    Int.ofNat 459232, Int.ofNat 78409, Int.ofNat 105918, Int.negSucc 86136, Int.negSucc 426729, Int.ofNat 86453, Int.ofNat 1092229, Int.ofNat 99200,
    Int.negSucc 2339713, Int.negSucc 1186093, Int.ofNat 1505085, Int.ofNat 20458178, Int.negSucc 70789904, Int.ofNat 179960154, Int.negSucc 70687427, Int.negSucc 1730817823,
    Int.ofNat 6611209804, Int.negSucc 10205488647, Int.ofNat 880405670, Int.ofNat 25874887342, Int.negSucc 50556339134, Int.ofNat 42551507700, Int.ofNat 1408627942, Int.negSucc 44664817290
],
  [
    Int.negSucc 6287547692346, Int.ofNat 8645281385924, Int.ofNat 180920270678, Int.negSucc 7095047646459, Int.ofNat 7346404618584, Int.negSucc 2842654259102, Int.negSucc 950910280250, Int.ofNat 1553135457814,
    Int.negSucc 531038136312, Int.negSucc 169098137883, Int.ofNat 226108921891, Int.negSucc 92096495273, Int.ofNat 17037713837, Int.ofNat 215540836, Int.negSucc 934507665, Int.ofNat 260279355,
    Int.negSucc 40191305, Int.ofNat 2185335, Int.negSucc 2657780, Int.ofNat 2527401, Int.ofNat 1559418, Int.ofNat 244307, Int.negSucc 139538, Int.negSucc 3477744,
    Int.ofNat 1539933, Int.ofNat 2021208, Int.negSucc 2655647, Int.ofNat 1242760, Int.ofNat 1415876, Int.negSucc 2033731, Int.ofNat 83841, Int.ofNat 843696,
    Int.negSucc 195727, Int.negSucc 48738, Int.negSucc 133340, Int.negSucc 120907, Int.ofNat 192922, Int.ofNat 425311, Int.negSucc 336336, Int.negSucc 893995,
    Int.ofNat 440000, Int.ofNat 1542430, Int.ofNat 611454, Int.negSucc 4401026, Int.ofNat 2582496, Int.ofNat 7464426, Int.negSucc 124657382, Int.ofNat 576554569,
    Int.negSucc 1119913427, Int.ofNat 299227352, Int.ofNat 3337492035, Int.negSucc 8102540795, Int.ofNat 8869440008, Int.negSucc 2367667959, Int.negSucc 8045651767, Int.ofNat 15164924685
],
  [
    Int.ofNat 22640169615664, Int.negSucc 25366629305666, Int.negSucc 11099176560183, Int.ofNat 26543264907394, Int.negSucc 15453654516210, Int.negSucc 5724167529, Int.ofNat 4669451725220, Int.negSucc 1864492872934,
    Int.negSucc 624602254379, Int.ofNat 788346516888, Int.negSucc 210139521768, Int.negSucc 65791072177, Int.ofNat 71117772472, Int.negSucc 27873571206, Int.ofNat 6712384797, Int.negSucc 1092308670,
    Int.ofNat 119290437, Int.negSucc 7978212, Int.ofNat 1521182, Int.negSucc 1222665, Int.ofNat 133393, Int.ofNat 192561, Int.ofNat 344537, Int.ofNat 165047,
    Int.negSucc 963526, Int.ofNat 713974, Int.ofNat 808, Int.negSucc 996108, Int.ofNat 748757, Int.ofNat 643497, Int.negSucc 534606, Int.negSucc 413147,
    Int.ofNat 188110, Int.ofNat 309457, Int.ofNat 7812, Int.negSucc 220513, Int.negSucc 385891, Int.ofNat 313388, Int.ofNat 1197620, Int.negSucc 478999,
    Int.negSucc 2642691, Int.negSucc 404464, Int.ofNat 2404819, Int.ofNat 22622021, Int.negSucc 88344316, Int.ofNat 236810065, Int.negSucc 196881558, Int.negSucc 1725946076,
    Int.ofNat 7514439190, Int.negSucc 12818408693, Int.ofNat 3976330831, Int.ofNat 26231920639, Int.negSucc 57206887852, Int.ofNat 52535213622, Int.negSucc 5154111221, Int.negSucc 44156505763
],
  [
    Int.negSucc 13535988390607, Int.ofNat 14068888402693, Int.ofNat 8625229007972, Int.negSucc 16059674320419, Int.ofNat 7145258924963, Int.ofNat 1954292250985, Int.negSucc 3029844457959, Int.ofNat 405023250441,
    Int.ofNat 856944510550, Int.negSucc 505980377188, Int.ofNat 10849354087, Int.ofNat 114941264968, Int.negSucc 67730810763, Int.ofNat 21823264595, Int.negSucc 4650236361, Int.ofNat 682507959,
    Int.negSucc 66469544, Int.ofNat 4738083, Int.ofNat 487895, Int.negSucc 516889, Int.negSucc 1282898, Int.negSucc 175311, Int.negSucc 343990, Int.ofNat 1950375,
    Int.ofNat 133421, Int.negSucc 1984225, Int.ofNat 1648096, Int.ofNat 203707, Int.negSucc 1649229, Int.ofNat 633977, Int.ofNat 415398, Int.negSucc 66611,
    Int.ofNat 31142, Int.negSucc 298423, Int.ofNat 31914, Int.ofNat 160661, Int.ofNat 207232, Int.negSucc 195172, Int.negSucc 713155, Int.ofNat 382607,
    Int.ofNat 1523911, Int.ofNat 56671, Int.negSucc 1553806, Int.negSucc 12659614, Int.ofNat 51630153, Int.negSucc 141034714, Int.ofNat 139152556, Int.ofNat 913385325,
    Int.negSucc 4231945464, Int.ofNat 7513886863, Int.negSucc 2958548285, Int.negSucc 14008156627, Int.ofNat 32170624922, Int.negSucc 30636227855, Int.ofNat 4610582328, Int.ofNat 23176287591
],
  [
    Int.ofNat 24783761397238, Int.negSucc 28678392898015, Int.negSucc 10500142412978, Int.ofNat 28898820633092, Int.negSucc 18653633531045, Int.ofNat 1611543350597, Int.ofNat 4914283349360, Int.negSucc 2629631879415,
    Int.negSucc 282870759511, Int.ofNat 834374603015, Int.negSucc 325293142553, Int.negSucc 9298762376, Int.ofNat 56938848819, Int.negSucc 26234056427, Int.ofNat 6819347832, Int.negSucc 1171211174,
    Int.ofNat 134546216, Int.negSucc 8720547, Int.ofNat 2871421, Int.negSucc 2479947, Int.negSucc 753179, Int.ofNat 34544, Int.ofNat 459036, Int.ofNat 1933046,
    Int.negSucc 1723057, Int.negSucc 371380, Int.ofNat 1385889, Int.negSucc 1563738, Int.negSucc 9528, Int.ofNat 1693196, Int.negSucc 611980, Int.negSucc 905529,
    Int.ofNat 334000, Int.ofNat 367859, Int.ofNat 94138, Int.negSucc 108977, Int.negSucc 574964, Int.negSucc 84137, Int.ofNat 1485520, Int.ofNat 349632,
    Int.negSucc 2846099, Int.negSucc 1775595, Int.ofNat 1745110, Int.ofNat 23448523, Int.negSucc 77831768, Int.ofNat 195085549, Int.negSucc 57235067, Int.negSucc 1988805782,
    Int.ofNat 7423468341, Int.negSucc 11223662019, Int.ofNat 407343270, Int.ofNat 29692961872, Int.negSucc 56901187051, Int.ofNat 47187044024, Int.ofNat 2507353638, Int.negSucc 50955279111
],
  [
    Int.negSucc 47058929430095, Int.ofNat 56108722006241, Int.ofNat 16937341280233, Int.negSucc 54585995330687, Int.ofNat 38577445571525, Int.negSucc 6001932134778, Int.negSucc 8972362353335, Int.ofNat 6063518149766,
    Int.negSucc 191986033940, Int.negSucc 1532159861741, Int.ofNat 790834885576, Int.negSucc 96385641626, Int.negSucc 70089303118, Int.ofNat 42033010776, Int.negSucc 11987722728, Int.ofNat 2179532103,
    Int.negSucc 262856144, Int.ofNat 16622985, Int.negSucc 7579068, Int.ofNat 6606101, Int.ofNat 3298314, Int.negSucc 40887, Int.negSucc 530592, Int.negSucc 6865233,
    Int.ofNat 3828711, Int.ofNat 3192849, Int.negSucc 5190946, Int.ofNat 3537677, Int.ofNat 1973383, Int.negSucc 4724518, Int.ofNat 924294, Int.ofNat 2072944,
    Int.negSucc 815979, Int.negSucc 434571, Int.negSucc 199817, Int.ofNat 235184, Int.ofNat 994415, Int.negSucc 122310, Int.negSucc 2628344, Int.negSucc 232382,
    Int.ofNat 5455402, Int.ofNat 2736205, Int.negSucc 3628632, Int.negSucc 46979920, Int.ofNat 163437866, Int.negSucc 417445372, Int.ofNat 181630514, Int.ofNat 3925579551,
    Int.negSucc 15150283029, Int.ofNat 23590396435, Int.negSucc 2513069018, Int.negSucc 58772164946, Int.ofNat 115848460738, Int.negSucc 98311190384, Int.negSucc 1908548056, Int.ofNat 101008468527
],
  [
    Int.ofNat 43801055192962, Int.negSucc 52262470219540, Int.negSucc 15696002140545, Int.ofNat 50801124837773, Int.negSucc 35979396934250, Int.ofNat 5652909660490, Int.ofNat 8344090985076, Int.negSucc 5668422335209,
    Int.ofNat 194830241838, Int.ofNat 1425447810675, Int.negSucc 740314099753, Int.ofNat 92400058005, Int.ofNat 64352394896, Int.negSucc 38943389082, Int.ofNat 11135430004, Int.negSucc 2027514488,
    Int.ofNat 244807939, Int.negSucc 15408503, Int.ofNat 7261826, Int.negSucc 6491104, Int.negSucc 2975816, Int.negSucc 143432, Int.ofNat 704886, Int.ofNat 6811591,
    Int.negSucc 4104478, Int.negSucc 2967216, Int.ofNat 5085525, Int.negSucc 3631808, Int.negSucc 1756598, Int.ofNat 4737853, Int.negSucc 929083, Int.negSucc 2176134,
    Int.ofNat 714440, Int.ofNat 516101, Int.ofNat 254824, Int.negSucc 95047, Int.negSucc 983704, Int.negSucc 329978, Int.ofNat 2468594, Int.ofNat 1011146,
    Int.negSucc 4775995, Int.negSucc 3607051, Int.ofNat 2408953, Int.ofNat 41053047, Int.negSucc 131196415, Int.ofNat 322701610, Int.negSucc 35113428, Int.negSucc 3599386850,
    Int.ofNat 12932274796, Int.negSucc 18880427307, Int.negSucc 921278463, Int.ofNat 53446114345, Int.negSucc 99188157662, Int.ofNat 79744074671, Int.ofNat 8349393764, Int.negSucc 92723312975
]
]

private def cd_HH_l3b_c5_fst_p4 : List (List Int) := [
  [
    Int.negSucc 67969793988484, Int.ofNat 77817771267845, Int.ofNat 30307079724917, Int.negSucc 79399410175750, Int.ofNat 49567950111003, Int.negSucc 2939191123694, Int.negSucc 13657642523661, Int.ofNat 6672994837273,
    Int.ofNat 1142451746873, Int.negSucc 2314235347980, Int.ofNat 804816166775, Int.ofNat 82945452507, Int.negSucc 175303504767, Int.ofNat 75864412112, Int.negSucc 19186275284, Int.ofNat 3234634018,
    Int.negSucc 365440680, Int.ofNat 23983755, Int.negSucc 6688930, Int.ofNat 5583036, Int.ofNat 1376475, Int.negSucc 428668, Int.negSucc 927575, Int.negSucc 3573248,
    Int.ofNat 3683916, Int.ofNat 126590, Int.negSucc 2476566, Int.ofNat 3631087, Int.negSucc 525990, Int.negSucc 3523012, Int.ofNat 1523584, Int.ofNat 1811859,
    Int.negSucc 798292, Int.negSucc 825113, Int.negSucc 106402, Int.ofNat 562458, Int.ofNat 1280163, Int.negSucc 706169, Int.negSucc 3720928, Int.ofNat 862970,
    Int.ofNat 8007954, Int.ofNat 2155063, Int.negSucc 6649292, Int.negSucc 68255332, Int.ofNat 256510734, Int.negSucc 677137538, Int.ofNat 481354363, Int.ofNat 5373024404,
    Int.negSucc 22434802409, Int.ofNat 37155050308, Int.negSucc 9145169761, Int.negSucc 81238750810, Int.ofNat 171070164241, Int.negSucc 153127716581, Int.ofNat 9373553862, Int.ofNat 137674100936
],
  [
    Int.ofNat 53157847555235, Int.negSucc 59715631460250, Int.negSucc 25776926282068, Int.ofNat 62294833291780, Int.negSucc 36582431420050, Int.ofNat 264579798591, Int.ofNat 10929426934032, Int.negSucc 4478716360214,
    Int.negSucc 1397577280580, Int.ofNat 1845948209579, Int.negSucc 509687742453, Int.negSucc 143722671886, Int.ofNat 163393055648, Int.negSucc 64711178263, Int.ofNat 15669520595, Int.negSucc 2560427958,
    Int.ofNat 280717868, Int.negSucc 18722168, Int.ofNat 3752230, Int.negSucc 3033277, Int.ofNat 190275, Int.ofNat 384030, Int.ofNat 909664, Int.ofNat 582409,
    Int.negSucc 2424005, Int.ofNat 1581169, Int.ofNat 169057, Int.negSucc 2413724, Int.ofNat 1717061, Int.ofNat 1679162, Int.negSucc 1326414, Int.negSucc 1122709,
    Int.ofNat 494095, Int.ofNat 794711, Int.ofNat 54390, Int.negSucc 448713, Int.negSucc 1030284, Int.ofNat 468432, Int.ofNat 2991740, Int.negSucc 588107,
    Int.negSucc 6244568, Int.negSucc 1806114, Int.ofNat 5186759, Int.ofNat 52199620, Int.negSucc 195037575, Int.ofNat 514218016, Int.negSucc 363690504, Int.negSucc 4096440217,
    Int.ofNat 17081942758, Int.negSucc 28257765409, Int.ofNat 6879706810, Int.ofNat 61958252560, Int.negSucc 130318220999, Int.ofNat 116622437271, Int.negSucc 7203945350, Int.negSucc 104695439283
],
  [
    Int.negSucc 69210085187615, Int.ofNat 79479108107454, Int.ofNat 30422156376748, Int.negSucc 80805703219692, Int.ofNat 50933131358873, Int.negSucc 3423197716197, Int.negSucc 13853324023274, Int.ofNat 6950792670030,
    Int.ofNat 1056339134316, Int.negSucc 2348313982461, Int.ofNat 844522735725, Int.ofNat 67885893446, Int.negSucc 172964983501, Int.ofNat 76114370939, Int.negSucc 19396292485, Int.ofNat 3287167342,
    Int.negSucc 373103887, Int.ofNat 24450115, Int.negSucc 6987826, Int.ofNat 5741307, Int.ofNat 1687166, Int.negSucc 456934, Int.negSucc 942677, Int.negSucc 3721489,
    Int.ofNat 3642668, Int.ofNat 330859, Int.negSucc 2659342, Int.ofNat 3596577, Int.negSucc 375369, Int.negSucc 3643661, Int.ofNat 1603052, Int.ofNat 1911811,
    Int.negSucc 922662, Int.negSucc 858586, Int.negSucc 115632, Int.ofNat 555204, Int.ofNat 1442241, Int.negSucc 631893, Int.negSucc 4029033, Int.ofNat 637510,
    Int.ofNat 8411071, Int.ofNat 2717830, Int.negSucc 6751795, Int.negSucc 69998604, Int.ofNat 257454033, Int.negSucc 673615354, Int.ofNat 437717776, Int.ofNat 5574099242,
    Int.negSucc 22828491370, Int.ofNat 37257763589, Int.negSucc 7952877641, Int.negSucc 84137252600, Int.ofNat 174291865335, Int.negSucc 154160098438, Int.ofNat 6867308439, Int.ofNat 142611803743
],
  [
    Int.ofNat 79564168500978, Int.negSucc 93058569379791, Int.negSucc 31910989498520, Int.ofNat 92602004839233, Int.negSucc 61776749187100, Int.ofNat 6938413831895, Int.ofNat 15559531036114, Int.negSucc 9083279978865,
    Int.negSucc 470122625603, Int.ofNat 2646392152701, Int.negSucc 1147625645846, Int.ofNat 38364729982, Int.ofNat 160027115169, Int.negSucc 79560123899, Int.ofNat 21317331336, Int.negSucc 3733645544,
    Int.ofNat 436429047, Int.negSucc 28163788, Int.ofNat 10204255, Int.negSucc 8545633, Int.negSucc 3817546, Int.ofNat 463754, Int.ofNat 801360, Int.ofNat 7513882,
    Int.negSucc 4828334, Int.negSucc 2859359, Int.ofNat 5649494, Int.negSucc 4740604, Int.negSucc 1499112, Int.ofNat 5756083, Int.negSucc 1642371, Int.negSucc 2619917,
    Int.ofNat 1258105, Int.ofNat 761818, Int.ofNat 171927, Int.negSucc 631301, Int.negSucc 1616368, Int.ofNat 870660, Int.ofNat 4517791, Int.negSucc 895339,
    Int.negSucc 9720197, Int.negSucc 2906719, Int.ofNat 7832522, Int.ofNat 82366395, Int.negSucc 305167585, Int.ofNat 799993013, Int.negSucc 527478459, Int.negSucc 6569595384,
    Int.ofNat 26987828072, Int.negSucc 44155009536, Int.ofNat 9674779442, Int.ofNat 99155274555, Int.negSucc 205937451624, Int.ofNat 182406690384, Int.negSucc 8347563015, Int.negSucc 168470625753
],
  [
    Int.negSucc 66024657588494, Int.ofNat 77248985316281, Int.ofNat 26433062674824, Int.negSucc 76839369706055, Int.ofNat 51314279441250, Int.negSucc 5804249447810, Int.negSucc 12906199543969, Int.ofNat 7554566539536,
    Int.ofNat 378632481827, Int.negSucc 2195299715301, Int.ofNat 955114860389, Int.negSucc 33655155274, Int.negSucc 132190126753, Int.ofNat 65897677463, Int.negSucc 17674434449, Int.ofNat 3097559855,
    Int.negSucc 362268769, Int.ofNat 23360354, Int.negSucc 8524183, Int.ofNat 7166353, Int.ofNat 3170800, Int.negSucc 349606, Int.negSucc 707137, Int.negSucc 6329328,
    Int.ofNat 4108807, Int.ofNat 2388480, Int.negSucc 4751560, Int.ofNat 3995818, Int.ofNat 1240994, Int.negSucc 4850733, Int.ofNat 1380173, Int.ofNat 2228941,
    Int.negSucc 1042812, Int.negSucc 655750, Int.negSucc 157102, Int.ofNat 497661, Int.ofNat 1362701, Int.negSucc 627039, Int.negSucc 3770175, Int.ofNat 565961,
    Int.ofNat 8023295, Int.ofNat 2662325, Int.negSucc 6303100, Int.negSucc 67847430, Int.ofNat 248764327, Int.negSucc 649493076, Int.ofNat 407059955, Int.ofNat 5448040142,
    Int.negSucc 22159153150, Int.ofNat 35981678279, Int.negSucc 7276293734, Int.negSucc 82129953442, Int.ofNat 169163058306, Int.negSucc 148876435563, Int.ofNat 5414537475, Int.ofNat 139715530968
],
  [
    Int.ofNat 71676705528149, Int.negSucc 81170511259106, Int.negSucc 33574840675387, Int.ofNat 83882082664563, Int.negSucc 50570557658995, Int.ofNat 1518495639336, Int.ofNat 14592614392416, Int.negSucc 6460362891794,
    Int.negSucc 1595636298443, Int.ofNat 2467003783500, Int.negSucc 754790362445, Int.negSucc 149053005706, Int.ofNat 205367290301, Int.negSucc 84193163971, Int.ofNat 20750778769, Int.negSucc 3435223985,
    Int.ofNat 381456383, Int.negSucc 25436342, Int.ofNat 5476163, Int.negSucc 4049964, Int.negSucc 824247, Int.ofNat 964664, Int.ofNat 554148, Int.ofNat 1102659,
    Int.negSucc 2133236, Int.ofNat 1027585, Int.ofNat 704833, Int.negSucc 2629936, Int.ofNat 1255579, Int.ofNat 2064398, Int.negSucc 1525288, Int.negSucc 1059690,
    Int.ofNat 876225, Int.ofNat 684045, Int.negSucc 88411, Int.negSucc 923314, Int.negSucc 1228255, Int.ofNat 1844362, Int.ofNat 3941229, Int.negSucc 2917937,
    Int.negSucc 9243289, Int.ofNat 387281, Int.ofNat 9544184, Int.ofNat 78202608, Int.negSucc 321232967, Int.ofNat 874928765, Int.negSucc 846401030, Int.negSucc 5741923170,
    Int.ofNat 26399356961, Int.negSucc 46652143217, Int.ofNat 17911515569, Int.ofNat 87961418550, Int.negSucc 200640951314, Int.ofNat 190014638037, Int.negSucc 26855918323, Int.negSucc 146652208355
],
  [
    Int.negSucc 29902765835281, Int.ofNat 31619878758800, Int.ofNat 18074137467277, Int.negSucc 35381918738762, Int.ofNat 16815611170444, Int.ofNat 3352881719198, Int.negSucc 6572191997214, Int.ofNat 1243880773512,
    Int.ofNat 1652933143509, Int.negSucc 1098818568414, Int.ofNat 79637019872, Int.ofNat 216920160002, Int.negSucc 137249527351, Int.ofNat 45673548065, Int.negSucc 9960220985, Int.ofNat 1493550132,
    Int.negSucc 149236939, Int.ofNat 10678299, Int.ofNat 917430, Int.negSucc 1502892, Int.negSucc 1846775, Int.negSucc 882956, Int.negSucc 102561, Int.ofNat 4512173,
    Int.negSucc 1091912, Int.negSucc 3538462, Int.ofNat 3521211, Int.negSucc 387472, Int.negSucc 2773235, Int.ofNat 1860305, Int.ofNat 712496, Int.negSucc 657316,
    Int.negSucc 190728, Int.negSucc 305130, Int.ofNat 243005, Int.ofNat 679389, Int.ofNat 390327, Int.negSucc 1622243, Int.negSucc 1662087, Int.ofNat 2888626,
    Int.ofNat 4398756, Int.negSucc 2450640, Int.negSucc 6092088, Int.negSucc 36188365, Int.ofNat 171155256, Int.negSucc 487231810, Int.ofNat 642125954, Int.ofNat 2288114960,
    Int.negSucc 12746053211, Int.ofNat 24966943709, Int.negSucc 14605279075, Int.negSucc 36114587208, Int.ofNat 96354759789, Int.negSucc 100025093612, Int.ofNat 26329832075, Int.ofNat 57791713180
],
  [
    Int.ofNat 15370535391714, Int.negSucc 16019457042562, Int.negSucc 9713293032499, Int.ofNat 18225774405927, Int.negSucc 8197724056813, Int.negSucc 2136001484130, Int.ofNat 3426283716169, Int.negSucc 488143327274,
    Int.negSucc 951127353636, Int.ofNat 570922101311, Int.negSucc 15944299931, Int.negSucc 127739666289, Int.ofNat 75937712885, Int.negSucc 24576572511, Int.ofNat 5255875116, Int.negSucc 774161043,
    Int.ofNat 75673263, Int.negSucc 5607544, Int.negSucc 1117538, Int.ofNat 1679309, Int.ofNat 955029, Int.ofNat 800378, Int.negSucc 283164, Int.negSucc 3565806,
    Int.ofNat 1689107, Int.ofNat 2120775, Int.negSucc 2625485, Int.ofNat 953917, Int.ofNat 1521155, Int.negSucc 1798445, Int.negSucc 297714, Int.ofNat 821192,
    Int.ofNat 196593, Int.ofNat 139, Int.negSucc 252137, Int.negSucc 565936, Int.negSucc 164641, Int.ofNat 1572174, Int.ofNat 940320, Int.negSucc 2784432,
    Int.negSucc 2912303, Int.ofNat 2902754, Int.ofNat 4858756, Int.ofNat 23342908, Int.negSucc 122568493, Int.ofNat 357979661, Int.negSucc 544294433, Int.negSucc 1294357833,
    Int.ofNat 8533605818, Int.negSucc 17912529532, Int.ofNat 12694293639, Int.ofNat 21073227610, Int.negSucc 64259648175, Int.ofNat 71004968579, Int.negSucc 24119296658, Int.negSucc 32392907888
]
]

private def cd_HH_l3b_c5_fst_p5 : List (List Int) := [
  [
    Int.negSucc 4140692137182, Int.ofNat 4988751440526, Int.ofNat 1395191719630, Int.negSucc 4791661557392, Int.ofNat 3493684065335, Int.negSucc 624591566178, Int.negSucc 774367726584, Int.ofNat 566992445218,
    Int.negSucc 41964507706, Int.negSucc 131289354939, Int.ofNat 74202038875, Int.negSucc 11850398539, Int.negSucc 5005380378, Int.ofNat 3456393317, Int.negSucc 1025584150, Int.ofNat 190764820,
    Int.negSucc 23440740, Int.ofNat 1689420, Int.negSucc 195908, Int.negSucc 375659, Int.ofNat 824741, Int.negSucc 629848, Int.ofNat 730535, Int.ofNat 467332,
    Int.negSucc 1463228, Int.ofNat 590841, Int.ofNat 117203, Int.negSucc 786082, Int.ofNat 683446, Int.ofNat 583561, Int.negSucc 193391, Int.negSucc 638156,
    Int.negSucc 240214, Int.ofNat 385413, Int.ofNat 220030, Int.ofNat 457026, Int.negSucc 141397, Int.negSucc 1599705, Int.negSucc 104865, Int.ofNat 2824695,
    Int.ofNat 1509851, Int.negSucc 3582816, Int.negSucc 3730842, Int.negSucc 13698881, Int.ofNat 89560667, Int.negSucc 273421177, Int.ofNat 496671117, Int.ofNat 543038671,
    Int.negSucc 5536187093, Int.ofNat 13129108448, Int.negSucc 11925827481, Int.negSucc 9702459171, Int.ofNat 41233844517, Int.negSucc 50856845792, Int.ofNat 23339679045, Int.ofNat 13672601855
],
  [
    Int.negSucc 34587142669475, Int.ofNat 39187726229627, Int.ofNat 16167023978437, Int.negSucc 40475062443820, Int.ofNat 24439162479001, Int.negSucc 764052497614, Int.negSucc 7040106829607, Int.ofNat 3129928689302,
    Int.ofNat 763060555427, Int.negSucc 1191189655810, Int.ofNat 366824326872, Int.ofNat 70445502379, Int.negSucc 98632854402, Int.ofNat 40534606940, Int.negSucc 10001148288, Int.ofNat 1656773228,
    Int.negSucc 184032840, Int.ofNat 12085019, Int.negSucc 3068072, Int.ofNat 2753555, Int.ofNat 399, Int.ofNat 82808, Int.negSucc 980768, Int.negSucc 1386032,
    Int.ofNat 2550832, Int.negSucc 773613, Int.negSucc 812583, Int.ofNat 2163939, Int.negSucc 1062220, Int.negSucc 1852658, Int.ofNat 1026062, Int.ofNat 1271272,
    Int.negSucc 329974, Int.negSucc 734703, Int.negSucc 174020, Int.ofNat 41782, Int.ofNat 888018, Int.ofNat 603551, Int.negSucc 2172109, Int.negSucc 1314833,
    Int.ofNat 3691058, Int.ofNat 3597322, Int.negSucc 1516403, Int.negSucc 29334741, Int.ofNat 84465799, Int.negSucc 197689449, Int.negSucc 58762941, Int.ofNat 2649128250,
    Int.negSucc 8904543528, Int.ofNat 12125304935, Int.ofNat 2781782804, Int.negSucc 39128198903, Int.ofNat 68633042401, Int.negSucc 52296901514, Int.negSucc 9922443584, Int.ofNat 67747776611
],
  [
    Int.ofNat 37716996489185, Int.negSucc 44660766045995, Int.negSucc 14136324394179, Int.ofNat 43803705733444, Int.negSucc 30328317764765, Int.ofNat 4259453245560, Int.ofNat 7258861325632, Int.negSucc 4659506192155,
    Int.ofNat 17081892572, Int.ofNat 1238075352753, Int.negSucc 601581289399, Int.ofNat 55952212393, Int.ofNat 63283392523, Int.negSucc 35143526879, Int.ofNat 9787250718, Int.negSucc 1754922505,
    Int.ofNat 209147268, Int.negSucc 13215071, Int.ofNat 5795834, Int.negSucc 5205326, Int.negSucc 2055859, Int.negSucc 267833, Int.ofNat 959914, Int.ofNat 5047783,
    Int.negSucc 3697531, Int.negSucc 1766168, Int.ofNat 3733881, Int.negSucc 3093780, Int.negSucc 817834, Int.ofNat 3857394, Int.negSucc 1037471, Int.negSucc 2059812,
    Int.ofNat 638173, Int.ofNat 691943, Int.ofNat 289076, Int.ofNat 77221, Int.negSucc 1129386, Int.negSucc 962682, Int.ofNat 2546078, Int.ofNat 2167074,
    Int.negSucc 4127849, Int.negSucc 5126589, Int.ofNat 946676, Int.ofNat 32291889, Int.negSucc 80476584, Int.ofNat 171137732, Int.ofNat 203855311, Int.negSucc 3117801815,
    Int.ofNat 9499041421, Int.negSucc 11455398277, Int.negSucc 6585903794, Int.ofNat 45621396478, Int.negSucc 73594230796, Int.ofNat 50886119115, Int.ofNat 18508210216, Int.negSucc 79952194599
],
  [
    Int.negSucc 68312046391212, Int.ofNat 80819758759499, Int.ofNat 25726978548630, Int.negSucc 79346433414961, Int.ofNat 54799207879453, Int.negSucc 7595654668707, Int.negSucc 13159293125038, Int.ofNat 8394814007303,
    Int.negSucc 2303699974, Int.negSucc 2243199674363, Int.ofNat 1081822857938, Int.negSucc 96469292809, Int.negSucc 116214385277, Int.ofNat 63974899141, Int.negSucc 17767061005, Int.ofNat 3180689804,
    Int.negSucc 378644063, Int.ofNat 24129854, Int.negSucc 10011485, Int.ofNat 8569902, Int.ofNat 4088856, Int.negSucc 93334, Int.negSucc 980013, Int.negSucc 8223323,
    Int.ofNat 5103775, Int.ofNat 3456051, Int.negSucc 6236280, Int.ofNat 4674681, Int.ofNat 1936109, Int.negSucc 6066981, Int.ofNat 1559293, Int.ofNat 2909392,
    Int.negSucc 1231557, Int.negSucc 818704, Int.negSucc 291737, Int.ofNat 293091, Int.ofNat 1701927, Int.ofNat 136950, Int.negSucc 4272667, Int.negSucc 978568,
    Int.ofNat 8239410, Int.ofNat 5150245, Int.negSucc 5002772, Int.negSucc 67315638, Int.ofNat 221566110, Int.negSucc 552061647, Int.ofNat 138663840, Int.ofNat 5754539736,
    Int.negSucc 21285510160, Int.ofNat 31914692454, Int.negSucc 508106689, Int.negSucc 85857958317, Int.ofNat 163245389504, Int.negSucc 134428543521, Int.negSucc 8625032096, Int.ofNat 147508686994
],
  [
    Int.ofNat 75531405835210, Int.negSucc 87144251403459, Int.negSucc 32464200176651, Int.ofNat 88114568470850, Int.negSucc 56360025602962, Int.ofNat 4459787814368, Int.ofNat 15028575495490, Int.negSucc 7848161143379,
    Int.negSucc 972831175052, Int.ofNat 2549036703572, Int.negSucc 963721868187, Int.negSucc 46215644693, Int.ofNat 179450028271, Int.negSucc 81158608061, Int.ofNat 20932529486, Int.negSucc 3576653033,
    Int.ofNat 408982239, Int.negSucc 26792177, Int.ofNat 7882375, Int.negSucc 6244913, Int.negSucc 2483018, Int.ofNat 737624, Int.ofNat 683546, Int.ofNat 4221394,
    Int.negSucc 3342859, Int.negSucc 978627, Int.ofNat 3171072, Int.negSucc 3559578, Int.negSucc 175478, Int.ofNat 3877085, Int.negSucc 1634134, Int.negSucc 1871370,
    Int.ofNat 1152941, Int.ofNat 745711, Int.ofNat 44811, Int.negSucc 764178, Int.negSucc 1541170, Int.ofNat 1283502, Int.ofNat 4436779, Int.negSucc 1705434,
    Int.negSucc 9696809, Int.negSucc 1698004, Int.ofNat 8679146, Int.ofNat 80591955, Int.negSucc 309631942, Int.ofNat 822996755, Int.negSucc 642566061, Int.negSucc 6231489147,
    Int.ofNat 26640026595, Int.negSucc 44858708096, Int.ofNat 12647202485, Int.ofNat 94590047507, Int.negSucc 203069782002, Int.ofNat 184485266130, Int.negSucc 15385524996, Int.negSucc 159297387071
],
  [
    Int.negSucc 32538793149600, Int.ofNat 34971136025984, Int.ofNat 18644866638969, Int.negSucc 38402790511532, Int.ofNat 19374150507608, Int.ofNat 2645153249671, Int.negSucc 7028496162278, Int.ofNat 1718188445926,
    Int.ofNat 1549829761087, Int.negSucc 1177576852283, Int.ofNat 145516982066, Int.ofNat 197220566742, Int.negSucc 136396840232, Int.ofNat 47048965395, Int.negSucc 10510792180, Int.ofNat 1610021529,
    Int.negSucc 164805176, Int.ofNat 11631163, Int.ofNat 345919, Int.negSucc 1090141, Int.negSucc 1426161, Int.negSucc 889917, Int.negSucc 158078, Int.ofNat 4082023,
    Int.negSucc 951323, Int.negSucc 3215377, Int.ofNat 3129511, Int.negSucc 274183, Int.negSucc 2554856, Int.ofNat 1543769, Int.ofNat 828773, Int.negSucc 459230,
    Int.negSucc 339308, Int.negSucc 364806, Int.ofNat 218603, Int.ofNat 662726, Int.ofNat 594482, Int.negSucc 1493051, Int.negSucc 2059749, Int.ofNat 2547393,
    Int.ofNat 4936146, Int.negSucc 1653457, Int.negSucc 6179644, Int.negSucc 39019864, Int.ofNat 174216502, Int.negSucc 487316203, Int.ofNat 585039036, Int.ofNat 2603934460,
    Int.negSucc 13445828465, Int.ofNat 25366796951, Int.negSucc 13025286664, Int.negSucc 40670175343, Int.ofNat 101962825521, Int.negSucc 102452879129, Int.ofNat 22833437623, Int.ofNat 65689015754
],
  [
    Int.ofNat 21685785072321, Int.negSucc 21616668879749, Int.negSucc 15489103951065, Int.ofNat 25884089847809, Int.negSucc 9686677264896, Int.negSucc 4763169175011, Int.ofNat 5046603923593, Int.negSucc 51753052052,
    Int.negSucc 1775214803034, Int.ofNat 836061214968, Int.ofNat 80745278668, Int.negSucc 248132265958, Int.ofNat 129771650914, Int.negSucc 39303959561, Int.ofNat 7987259723, Int.negSucc 1118734197,
    Int.ofNat 102407196, Int.negSucc 7934054, Int.negSucc 2975245, Int.ofNat 3754304, Int.ofNat 2325816, Int.ofNat 1318457, Int.negSucc 421379, Int.negSucc 7208034,
    Int.ofNat 3202717, Int.ofNat 4382741, Int.negSucc 5378127, Int.ofNat 1973693, Int.ofNat 3163759, Int.negSucc 3708612, Int.negSucc 472819, Int.ofNat 1607425,
    Int.ofNat 203100, Int.ofNat 30848, Int.negSucc 436565, Int.negSucc 908517, Int.negSucc 203447, Int.ofNat 2518025, Int.ofNat 1367269, Int.negSucc 4520889,
    Int.negSucc 4333504, Int.ofNat 4888766, Int.ofNat 7643297, Int.ofNat 34146294, Int.negSucc 185716881, Int.ofNat 547248586, Int.negSucc 869712179, Int.negSucc 1780132643,
    Int.ofNat 12621590971, Int.negSucc 27169252772, Int.ofNat 20422070243, Int.ofNat 29416202039, Int.negSucc 94917153039, Int.ofNat 107351811983, Int.negSucc 39440233250, Int.negSucc 44224185284
],
  [
    Int.ofNat 11229950677653, Int.negSucc 14403846845056, Int.negSucc 2204759632788, Int.ofNat 12854066023063, Int.negSucc 11141167070439, Int.ofNat 3228963841239, Int.ofNat 1926981070761, Int.negSucc 2103121924865,
    Int.ofNat 489343592533, Int.ofNat 336496924503, Int.negSucc 296065266265, Int.ofNat 93200125621, Int.negSucc 6623680442, Int.negSucc 5259919078, Int.ofNat 2270511353, Int.negSucc 492350304,
    Int.ofNat 67112060, Int.negSucc 3662948, Int.ofNat 3918184, Int.negSucc 4268720, Int.negSucc 1199703, Int.negSucc 968951, Int.ofNat 1109391, Int.ofNat 5336224,
    Int.negSucc 4026711, Int.negSucc 1899800, Int.ofNat 3775006, Int.negSucc 2881166, Int.negSucc 954595, Int.ofNat 3638789, Int.negSucc 502859, Int.negSucc 1997793,
    Int.ofNat 69850, Int.ofNat 593305, Int.ofNat 429144, Int.ofNat 602574, Int.negSucc 553604, Int.negSucc 2259896, Int.ofNat 743097, Int.ofNat 4216211,
    Int.ofNat 209269, Int.negSucc 6245022, Int.negSucc 4203362, Int.negSucc 1904324, Int.ofNat 67770216, Int.negSucc 238705565, Int.ofNat 661672308, Int.negSucc 744959464,
    Int.negSucc 2205320652, Int.ofNat 10087511380, Int.negSucc 16605463665, Int.ofNat 8803286019, Int.ofNat 15292010704, Int.negSucc 36469064583, Int.ofNat 35408213313, Int.negSucc 19854932367
]
]

private def cd_HH_l3b_c5_fst_p6 : List (List Int) := [
  [
    Int.negSucc 43253395166811, Int.ofNat 49048934905894, Int.ofNat 20141426442770, Int.negSucc 50609471163764, Int.ofNat 30643232665450, Int.negSucc 1030195723170, Int.negSucc 8795239150010, Int.ofNat 3941465476626,
    Int.ofNat 935846815683, Int.negSucc 1488483623443, Int.ofNat 463220230712, Int.ofNat 85170959981, Int.negSucc 122374173759, Int.ofNat 50492434014, Int.negSucc 12482427195, Int.ofNat 2070702739,
    Int.negSucc 230299416, Int.ofNat 15084532, Int.negSucc 3941051, Int.ofNat 3594491, Int.negSucc 22864, Int.ofNat 196007, Int.negSucc 1349775, Int.negSucc 1900192,
    Int.ofNat 3439749, Int.negSucc 981245, Int.negSucc 1123566, Int.ofNat 2848020, Int.negSucc 1380426, Int.negSucc 2477099, Int.ofNat 1340856, Int.ofNat 1732645,
    Int.negSucc 413106, Int.negSucc 991459, Int.negSucc 256457, Int.negSucc 20568, Int.ofNat 1182307, Int.ofNat 1027133, Int.negSucc 2798652, Int.negSucc 2153163,
    Int.ofNat 4520197, Int.ofNat 5233745, Int.negSucc 1356479, Int.negSucc 35300956, Int.ofNat 92826431, Int.negSucc 205880986, Int.negSucc 162437937, Int.ofNat 3307284098,
    Int.negSucc 10467940227, Int.ofNat 13274605306, Int.ofNat 5665587171, Int.negSucc 48569253263, Int.ofNat 80953489175, Int.negSucc 58298929743, Int.negSucc 16782848653, Int.ofNat 84564895351
],
  [
    Int.ofNat 30732995624936, Int.negSucc 35056012829456, Int.negSucc 13938581079600, Int.ofNat 35922746989052, Int.negSucc 22164550446401, Int.ofNat 1099035888484, Int.ofNat 6202549079889, Int.negSucc 2933017378241,
    Int.negSucc 573433403868, Int.ofNat 1050132486247, Int.negSucc 350151931918, Int.negSucc 46495142663, Int.ofNat 82254218498, Int.negSucc 34912823956, Int.ofNat 8750098952, Int.negSucc 1465716367,
    Int.ofNat 164359885, Int.negSucc 10746062, Int.ofNat 2822013, Int.negSucc 2402721, Int.negSucc 195867, Int.negSucc 152808, Int.ofNat 1101589, Int.ofNat 1013774,
    Int.negSucc 2276496, Int.ofNat 770425, Int.ofNat 657919, Int.negSucc 1799226, Int.ofNat 1062254, Int.ofNat 1689532, Int.negSucc 1142598, Int.negSucc 1393862,
    Int.ofNat 484741, Int.ofNat 840734, Int.ofNat 218521, Int.ofNat 103678, Int.negSucc 1191218, Int.negSucc 1141482, Int.ofNat 2573752, Int.ofNat 2441904,
    Int.negSucc 3668267, Int.negSucc 5398655, Int.ofNat 511702, Int.ofNat 24729296, Int.negSucc 46883238, Int.ofNat 77535760, Int.ofNat 295469492, Int.negSucc 2529519172,
    Int.ofNat 6765964540, Int.negSucc 6574841178, Int.negSucc 8586642655, Int.ofNat 36726089082, Int.negSucc 53035692702, Int.ofNat 31478507159, Int.ofNat 20841889178, Int.negSucc 64154025795
],
  [
    Int.negSucc 53267366057654, Int.ofNat 62375472938832, Int.ofNat 21229000114264, Int.negSucc 61980602911499, Int.ofNat 41499793701882, Int.negSucc 4780787585492, Int.negSucc 10396743400819, Int.ofNat 6128549158093,
    Int.ofNat 280093455885, Int.negSucc 1767509962366, Int.ofNat 775219014769, Int.negSucc 30559656320, Int.negSucc 105471378518, Int.ofNat 52918874761, Int.negSucc 14229006334, Int.ofNat 2497565081,
    Int.negSucc 292220496, Int.ofNat 18921376, Int.negSucc 6465522, Int.ofNat 5047439, Int.ofNat 2674148, Int.negSucc 379725, Int.negSucc 709990, Int.negSucc 3840510,
    Int.ofNat 2627043, Int.ofNat 1448030, Int.negSucc 3074605, Int.ofNat 2573335, Int.ofNat 636002, Int.negSucc 3364118, Int.ofNat 1402152, Int.ofNat 1844235,
    Int.negSucc 1142403, Int.negSucc 710461, Int.negSucc 136756, Int.ofNat 336541, Int.ofNat 1626539, Int.negSucc 101580, Int.negSucc 3972071, Int.negSucc 530124,
    Int.ofNat 7371623, Int.ofNat 4198258, Int.negSucc 4945785, Int.negSucc 55520241, Int.ofNat 181815969, Int.negSucc 451238177, Int.ofNat 120822240, Int.ofNat 4688995774,
    Int.negSucc 17412364477, Int.ofNat 26173513379, Int.negSucc 543629868, Int.negSucc 70174711422, Int.ofNat 133790222792, Int.negSucc 110723178149, Int.negSucc 5838539819, Int.ofNat 119279500795
],
  [
    Int.ofNat 57472065558971, Int.negSucc 66523587775220, Int.negSucc 24310084264187, Int.ofNat 67006040327070, Int.negSucc 43295827216006, Int.ofNat 3782103542892, Int.ofNat 11383287888409, Int.negSucc 6110752103151,
    Int.negSucc 642441313668, Int.ofNat 1930275315913, Int.negSucc 754754580588, Int.negSucc 20597503734, Int.ofNat 131635129004, Int.negSucc 60743268747, Int.ofNat 15803346566, Int.negSucc 2715955752,
    Int.ofNat 312057257, Int.negSucc 20603319, Int.ofNat 5604390, Int.negSucc 3794169, Int.negSucc 2519960, Int.ofNat 1081839, Int.negSucc 13060, Int.ofNat 1986657,
    Int.negSucc 862514, Int.negSucc 929369, Int.ofNat 1786635, Int.negSucc 1574680, Int.negSucc 484003, Int.ofNat 2029856, Int.negSucc 1178543, Int.negSucc 867782,
    Int.ofNat 1187891, Int.ofNat 328850, Int.negSucc 136029, Int.negSucc 873749, Int.negSucc 1288061, Int.ofNat 1963016, Int.ofNat 3785253, Int.negSucc 2910228,
    Int.negSucc 8655730, Int.ofNat 474518, Int.ofNat 9103934, Int.ofNat 69128591, Int.negSucc 282614062, Int.ofNat 766582326, Int.negSucc 738493094, Int.negSucc 5066942159,
    Int.ofNat 23245474242, Int.negSucc 40998888999, Int.ofNat 15544508268, Int.ofNat 77764606743, Int.negSucc 176907436281, Int.ofNat 167442125328, Int.negSucc 23817007752, Int.negSucc 128837398373
],
  [
    Int.ofNat 756425044307, Int.negSucc 3004653886497, Int.ofNat 3537834873727, Int.ofNat 517733252835, Int.negSucc 4632689350622, Int.ofNat 3826780639189, Int.negSucc 304486472435, Int.negSucc 1457801138165,
    Int.ofNat 925431600130, Int.negSucc 38127266507, Int.negSucc 234255676397, Int.ofNat 146836174423, Int.negSucc 47245653367, Int.ofNat 9212827763, Int.negSucc 1029586320, Int.ofNat 21925945,
    Int.ofNat 13520831, Int.ofNat 37702, Int.ofNat 3803256, Int.negSucc 4348110, Int.negSucc 1624310, Int.negSucc 1092114, Int.ofNat 825533, Int.ofNat 6359330,
    Int.negSucc 3919233, Int.negSucc 2923374, Int.ofNat 4571568, Int.negSucc 2752947, Int.negSucc 1843804, Int.ofNat 3841098, Int.negSucc 106222, Int.negSucc 1861443,
    Int.negSucc 78385, Int.ofNat 330287, Int.ofNat 425158, Int.ofNat 673990, Int.negSucc 175958, Int.negSucc 2198948, Int.negSucc 165012, Int.ofNat 3996569,
    Int.ofNat 1715929, Int.negSucc 5210043, Int.negSucc 5180244, Int.negSucc 12047527, Int.ofNat 98486944, Int.negSucc 312307265, Int.ofNat 664474340, Int.ofNat 118937466,
    Int.negSucc 5273840902, Int.ofNat 14502801276, Int.negSucc 16211952337, Int.negSucc 4106615877, Int.ofNat 38993050708, Int.negSucc 55495811535, Int.ofNat 33609523072, Int.ofNat 1835944998
],
  [
    Int.negSucc 27034831481992, Int.ofNat 35099472677137, Int.ofNat 4536884168058, Int.negSucc 30866803290784, Int.ofNat 27630867014557, Int.negSucc 8535267255646, Int.negSucc 4539736446522, Int.ofNat 5337106495219,
    Int.negSucc 1369017820323, Int.negSucc 793165479244, Int.ofNat 755590936664, Int.negSucc 253204617487, Int.ofNat 25632676895, Int.ofNat 10672395854, Int.negSucc 5221373879, Int.ofNat 1174539647,
    Int.negSucc 163538893, Int.ofNat 9227108, Int.negSucc 8981489, Int.ofNat 8900432, Int.ofNat 4179677, Int.ofNat 1263714, Int.negSucc 1319678, Int.negSucc 11433787,
    Int.ofNat 6640816, Int.ofNat 5497127, Int.negSucc 8483458, Int.ofNat 5076748, Int.ofNat 3474803, Int.negSucc 7270739, Int.ofNat 754827, Int.ofNat 3504957,
    Int.negSucc 544422, Int.negSucc 696253, Int.negSucc 638688, Int.negSucc 721860, Int.ofNat 1026717, Int.ofNat 2782687, Int.negSucc 1712586, Int.negSucc 5454972,
    Int.ofNat 1410695, Int.ofNat 8849538, Int.ofNat 4333327, Int.negSucc 12168279, Int.negSucc 36897316, Int.ofNat 180120601, Int.negSucc 807327354, Int.ofNat 2211085208,
    Int.negSucc 1895697591, Int.negSucc 5741559001, Int.ofNat 20905537189, Int.negSucc 30036627274, Int.ofNat 16537645374, Int.ofNat 16703342519, Int.negSucc 46975206437, Int.ofNat 57934711258
],
  [
    Int.ofNat 38773925396489, Int.negSucc 47224218014319, Int.negSucc 12154559831959, Int.ofNat 44805333189985, Int.negSucc 33681811887131, Int.ofNat 6708658148487, Int.ofNat 7180026178323, Int.negSucc 5638653053680,
    Int.ofNat 594215045167, Int.ofNat 1232572368031, Int.negSucc 756212393230, Int.ofNat 148052820095, Int.ofNat 34892868395, Int.negSucc 29959343497, Int.ofNat 9299021781, Int.negSucc 1768539813,
    Int.ofNat 220670324, Int.negSucc 13440107, Int.ofNat 7996857, Int.negSucc 7564483, Int.negSucc 3141019, Int.negSucc 883219, Int.ofNat 1539848, Int.ofNat 8365640,
    Int.negSucc 5786290, Int.negSucc 3341434, Int.ofNat 6197487, Int.negSucc 4487530, Int.negSucc 1778445, Int.ofNat 5977465, Int.negSucc 1259024, Int.negSucc 3241725,
    Int.ofNat 751352, Int.ofNat 990002, Int.ofNat 555434, Int.ofNat 517205, Int.negSucc 1513549, Int.negSucc 2503144, Int.ofNat 2945671, Int.ofNat 5098726,
    Int.negSucc 3602608, Int.negSucc 9362334, Int.negSucc 2231744, Int.ofNat 25939631, Int.negSucc 13089926, Int.negSucc 50279637, Int.ofNat 710306507, Int.negSucc 3242027188,
    Int.ofNat 6244885184, Int.negSucc 1488576803, Int.negSucc 19097961795, Int.ofNat 45823156678, Int.negSucc 49959755479, Int.ofNat 13621611349, Int.ofNat 44116939871, Int.negSucc 83394273421
],
  [
    Int.negSucc 58759718838048, Int.ofNat 66101050903205, Int.ofNat 28323990279923, Int.negSucc 68840229706442, Int.ofNat 40614280507067, Int.negSucc 462472173977, Int.negSucc 12055902613206, Int.ofNat 5010140876999,
    Int.ofNat 1501406429811, Int.negSucc 2035189916795, Int.ofNat 572050654196, Int.ofNat 152754247551, Int.negSucc 178523577926, Int.ofNat 71096997037, Int.negSucc 17267296013, Int.ofNat 2827692954,
    Int.negSucc 310377282, Int.ofNat 20791138, Int.negSucc 3683530, Int.ofNat 2488861, Int.negSucc 25495, Int.negSucc 557253, Int.negSucc 1143382, Int.ofNat 831189,
    Int.ofNat 1823658, Int.negSucc 2263780, Int.ofNat 684251, Int.ofNat 1876407, Int.negSucc 2282847, Int.negSucc 1203310, Int.ofNat 1796645, Int.ofNat 1278876,
    Int.negSucc 910943, Int.negSucc 1077181, Int.negSucc 65755, Int.ofNat 431594, Int.ofNat 1755749, Int.negSucc 87510, Int.negSucc 4403145, Int.negSucc 433206,
    Int.ofNat 7997427, Int.ofNat 4309972, Int.negSucc 5668267, Int.negSucc 58936256, Int.ofNat 195565471, Int.negSucc 489538430, Int.ofNat 170534848, Int.ofNat 4884314858,
    Int.negSucc 18465615688, Int.ofNat 28196567486, Int.negSucc 1644974802, Int.negSucc 73294971099, Int.ofNat 141863346529, Int.negSucc 119106853731, Int.negSucc 3435056442, Int.ofNat 123712101575
]
]

def cd_HH_l3b_c5_fst_M : List (List Int) := cd_HH_l3b_c5_fst_p0 ++ cd_HH_l3b_c5_fst_p1 ++ cd_HH_l3b_c5_fst_p2 ++ cd_HH_l3b_c5_fst_p3 ++ cd_HH_l3b_c5_fst_p4 ++ cd_HH_l3b_c5_fst_p5 ++ cd_HH_l3b_c5_fst_p6
def cd_HH_l3b_c5_fst : List (List Int) × Nat := (cd_HH_l3b_c5_fst_M, 9503684325709409)

private def cd_HH_l3b_c5_snd_p0 : List (List Int) := [
  [
    Int.negSucc 20915, Int.negSucc 46168, Int.negSucc 33843, Int.negSucc 39921, Int.negSucc 9565, Int.negSucc 23082, Int.ofNat 30793, Int.ofNat 7525,
    Int.ofNat 81110, Int.ofNat 42939, Int.ofNat 119750, Int.ofNat 53068, Int.ofNat 105451, Int.ofNat 5896, Int.ofNat 5703, Int.negSucc 65866,
    Int.negSucc 123298, Int.negSucc 36279, Int.negSucc 108624, Int.ofNat 110393, Int.ofNat 85350, Int.ofNat 56418, Int.ofNat 90964, Int.negSucc 190532,
    Int.negSucc 122200, Int.ofNat 106388, Int.ofNat 114822, Int.negSucc 13928, Int.negSucc 102106, Int.ofNat 3078, Int.ofNat 61631, Int.negSucc 10303,
    Int.negSucc 23629, Int.ofNat 7892, Int.ofNat 5732, Int.negSucc 3174, Int.negSucc 779, Int.ofNat 819, Int.ofNat 2, Int.negSucc 144,
    Int.ofNat 25, Int.ofNat 16, Int.negSucc 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 30372, Int.ofNat 28509, Int.ofNat 43955, Int.ofNat 39398, Int.negSucc 5209, Int.ofNat 53511, Int.negSucc 80613, Int.ofNat 58774,
    Int.negSucc 163428, Int.ofNat 48159, Int.negSucc 213573, Int.ofNat 33323, Int.negSucc 175609, Int.ofNat 40331, Int.negSucc 24810, Int.ofNat 59598,
    Int.ofNat 147081, Int.ofNat 6997, Int.ofNat 136018, Int.negSucc 126083, Int.negSucc 74559, Int.negSucc 69821, Int.negSucc 81169, Int.ofNat 179666,
    Int.ofNat 113976, Int.negSucc 55497, Int.negSucc 153777, Int.negSucc 13667, Int.ofNat 149416, Int.negSucc 7813, Int.negSucc 84655, Int.ofNat 20841,
    Int.ofNat 28980, Int.negSucc 13059, Int.negSucc 5862, Int.ofNat 4578, Int.ofNat 459, Int.negSucc 1046, Int.ofNat 111, Int.ofNat 159,
    Int.negSucc 47, Int.negSucc 14, Int.ofNat 8, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 44441, Int.negSucc 91502, Int.negSucc 71942, Int.negSucc 79666, Int.negSucc 20540, Int.negSucc 46939, Int.ofNat 64582, Int.ofNat 13646,
    Int.ofNat 170081, Int.ofNat 84576, Int.ofNat 250306, Int.ofNat 105115, Int.ofNat 219627, Int.ofNat 9770, Int.ofNat 12136, Int.negSucc 135654,
    Int.negSucc 254004, Int.negSucc 74291, Int.negSucc 222528, Int.ofNat 226862, Int.ofNat 175818, Int.ofNat 116931, Int.ofNat 184431, Int.negSucc 390626,
    Int.negSucc 251062, Int.ofNat 217612, Int.ofNat 238506, Int.negSucc 29521, Int.negSucc 211767, Int.ofNat 7814, Int.ofNat 127174, Int.negSucc 22017,
    Int.negSucc 48508, Int.ofNat 16484, Int.ofNat 11698, Int.negSucc 6570, Int.negSucc 1571, Int.ofNat 1687, Int.negSucc 1, Int.negSucc 295,
    Int.ofNat 52, Int.ofNat 34, Int.negSucc 13, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 34834, Int.ofNat 36379, Int.ofNat 51428, Int.ofNat 45694, Int.negSucc 2146, Int.ofNat 55817, Int.negSucc 84862, Int.ofNat 54088,
    Int.negSucc 176637, Int.ofNat 35415, Int.negSucc 233203, Int.ofNat 18012, Int.negSucc 191679, Int.ofNat 35538, Int.negSucc 22581, Int.ofNat 72810,
    Int.ofNat 170140, Int.ofNat 18373, Int.ofNat 151713, Int.negSucc 144725, Int.negSucc 94256, Int.negSucc 82026, Int.negSucc 94963, Int.ofNat 216718,
    Int.ofNat 138886, Int.negSucc 79887, Int.negSucc 176765, Int.negSucc 6921, Int.ofNat 168008, Int.negSucc 10041, Int.negSucc 95467, Int.ofNat 23008,
    Int.ofNat 33129, Int.negSucc 14479, Int.negSucc 6894, Int.ofNat 5136, Int.ofNat 609, Int.negSucc 1192, Int.ofNat 107, Int.ofNat 186,
    Int.negSucc 51, Int.negSucc 17, Int.ofNat 10, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 51636, Int.negSucc 87492, Int.negSucc 83618, Int.negSucc 77985, Int.negSucc 24237, Int.negSucc 48925, Int.ofNat 73122, Int.ofNat 8473,
    Int.ofNat 191886, Int.ofNat 78368, Int.ofNat 279809, Int.ofNat 99488, Int.ofNat 243138, Int.ofNat 3061, Int.ofNat 14370, Int.negSucc 145215,
    Int.negSucc 272536, Int.negSucc 77957, Int.negSucc 235295, Int.ofNat 241764, Int.ofNat 188265, Int.ofNat 127507, Int.ofNat 189068, Int.negSucc 413131,
    Int.negSucc 267033, Int.ofNat 228132, Int.ofNat 261738, Int.negSucc 33662, Int.negSucc 231632, Int.ofNat 12653, Int.ofNat 137187, Int.negSucc 25997,
    Int.negSucc 51570, Int.ofNat 18376, Int.ofNat 12218, Int.negSucc 7150, Int.negSucc 1582, Int.ofNat 1808, Int.negSucc 21, Int.negSucc 312,
    Int.ofNat 58, Int.ofNat 35, Int.negSucc 14, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 42863, Int.ofNat 50963, Int.ofNat 64966, Int.ofNat 57140, Int.ofNat 3694, Int.ofNat 59488, Int.negSucc 91855, Int.ofNat 44385,
    Int.negSucc 199464, Int.ofNat 10510, Int.negSucc 267466, Int.negSucc 11628, Int.negSucc 219636, Int.ofNat 25751, Int.negSucc 17879, Int.ofNat 97035,
    Int.ofNat 211879, Int.ofNat 39996, Int.ofNat 179463, Int.negSucc 178264, Int.negSucc 130706, Int.negSucc 104296, Int.negSucc 119887, Int.ofNat 284547,
    Int.ofNat 184611, Int.negSucc 125448, Int.negSucc 218326, Int.ofNat 6130, Int.ofNat 201248, Int.negSucc 14191, Int.negSucc 114819, Int.ofNat 26841,
    Int.ofNat 40601, Int.negSucc 16994, Int.negSucc 8771, Int.ofNat 6133, Int.ofNat 889, Int.negSucc 1453, Int.ofNat 98, Int.ofNat 233,
    Int.negSucc 57, Int.negSucc 23, Int.ofNat 11, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 61354, Int.negSucc 75851, Int.negSucc 99178, Int.negSucc 71368, Int.negSucc 28526, Int.negSucc 51081, Int.ofNat 85684, Int.negSucc 3272,
    Int.ofNat 221854, Int.ofNat 60410, Int.ofNat 318666, Int.ofNat 81609, Int.ofNat 272980, Int.negSucc 10181, Int.ofNat 18247, Int.negSucc 153587,
    Int.negSucc 290694, Int.negSucc 78833, Int.negSucc 246070, Int.ofNat 255189, Int.ofNat 198996, Int.ofNat 139185, Int.ofNat 187132, Int.negSucc 429484,
    Int.negSucc 279872, Int.ofNat 232078, Int.ofNat 288759, Int.negSucc 37599, Int.negSucc 254974, Int.ofNat 20166, Int.ofNat 147926, Int.negSucc 31712,
    Int.negSucc 54314, Int.ofNat 20810, Int.ofNat 12483, Int.negSucc 7814, Int.negSucc 1508, Int.ofNat 1928, Int.negSucc 57, Int.negSucc 325,
    Int.ofNat 66, Int.ofNat 35, Int.negSucc 15, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 52479, Int.ofNat 68446, Int.ofNat 81392, Int.ofNat 70361, Int.ofNat 11505, Int.ofNat 62461, Int.negSucc 98555, Int.ofNat 30182,
    Int.negSucc 224264, Int.negSucc 22843, Int.negSucc 305469, Int.negSucc 50705, Int.negSucc 250375, Int.ofNat 11892, Int.negSucc 10812, Int.ofNat 126479,
    Int.ofNat 261255, Int.ofNat 67973, Int.ofNat 210568, Int.negSucc 217413, Int.negSucc 175739, Int.negSucc 131145, Int.negSucc 148882, Int.ofNat 366380,
    Int.ofNat 240159, Int.negSucc 182573, Int.negSucc 267654, Int.ofNat 23748, Int.ofNat 239767, Int.negSucc 19612, Int.negSucc 137201, Int.ofNat 31275,
    Int.ofNat 49323, Int.negSucc 19869, Int.negSucc 10998, Int.ofNat 7282, Int.ofNat 1231, Int.negSucc 1759, Int.ofNat 83, Int.ofNat 290,
    Int.negSucc 64, Int.negSucc 30, Int.ofNat 14, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_HH_l3b_c5_snd_p1 : List (List Int) := [
  [
    Int.negSucc 69829, Int.negSucc 49943, Int.negSucc 112228, Int.negSucc 54581, Int.negSucc 30516, Int.negSucc 51594, Int.ofNat 99188, Int.negSucc 25518,
    Int.ofNat 249234, Int.ofNat 20546, Int.ofNat 350015, Int.ofNat 39978, Int.ofNat 294202, Int.negSucc 32371, Int.ofNat 23880, Int.negSucc 149410,
    Int.negSucc 289123, Int.negSucc 69208, Int.negSucc 239200, Int.ofNat 249999, Int.ofNat 192902, Int.ofNat 142715, Int.ofNat 164807, Int.negSucc 408231,
    Int.negSucc 268959, Int.ofNat 209552, Int.ofNat 301228, Int.negSucc 36811, Int.negSucc 266463, Int.ofNat 29160, Int.ofNat 150237, Int.negSucc 37542,
    Int.negSucc 53183, Int.ofNat 22616, Int.ofNat 11605, Int.negSucc 8091, Int.negSucc 1222, Int.ofNat 1923, Int.negSucc 114, Int.negSucc 312,
    Int.ofNat 73, Int.ofNat 32, Int.negSucc 15, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 60443, Int.ofNat 79998, Int.ofNat 95416, Int.ofNat 78103, Int.ofNat 19618, Int.ofNat 61396, Int.negSucc 100579, Int.ofNat 14862,
    Int.negSucc 239132, Int.negSucc 53607, Int.negSucc 329755, Int.negSucc 85614, Int.negSucc 269349, Int.negSucc 1687, Int.negSucc 2927, Int.ofNat 149767,
    Int.ofNat 297443, Int.ofNat 93046, Int.ofNat 229525, Int.negSucc 244981, Int.negSucc 212567, Int.negSucc 152066, Int.negSucc 168045, Int.ofNat 428908,
    Int.ofNat 283595, Int.negSucc 230470, Int.negSucc 304937, Int.ofNat 41505, Int.ofNat 266927, Int.negSucc 25272, Int.negSucc 152633, Int.ofNat 34661,
    Int.ofNat 55394, Int.negSucc 21867, Int.negSucc 12591, Int.ofNat 8075, Int.ofNat 1491, Int.negSucc 1973, Int.ofNat 67, Int.ofNat 330,
    Int.negSucc 68, Int.negSucc 36, Int.ofNat 15, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 71785, Int.negSucc 4026, Int.negSucc 113983, Int.negSucc 22669, Int.negSucc 26764, Int.negSucc 47930, Int.ofNat 108324, Int.negSucc 60550,
    Int.ofNat 258116, Int.negSucc 49392, Int.ofNat 350252, Int.negSucc 35163, Int.ofNat 286619, Int.negSucc 64330, Int.ofNat 30925, Int.negSucc 119481,
    Int.negSucc 244495, Int.negSucc 40724, Int.negSucc 196394, Int.ofNat 206025, Int.ofNat 152326, Int.ofNat 126505, Int.ofNat 107578, Int.negSucc 313462,
    Int.negSucc 210484, Int.ofNat 138927, Int.ofNat 275692, Int.negSucc 26115, Int.negSucc 246304, Int.ofNat 37390, Int.ofNat 132729, Int.negSucc 40959,
    Int.negSucc 43955, Int.ofNat 22199, Int.ofNat 8589, Int.negSucc 7379, Int.negSucc 594, Int.ofNat 1643, Int.negSucc 189, Int.negSucc 247,
    Int.ofNat 74, Int.ofNat 22, Int.negSucc 13, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 62510, Int.ofNat 70830, Int.ofNat 99980, Int.ofNat 68737, Int.ofNat 25393, Int.ofNat 52030, Int.negSucc 92982, Int.ofNat 6168,
    Int.negSucc 229344, Int.negSucc 60898, Int.negSucc 318097, Int.negSucc 91270, Int.negSucc 258195, Int.negSucc 5519, Int.ofNat 1849, Int.ofNat 149635,
    Int.ofNat 289760, Int.ofNat 99253, Int.ofNat 214736, Int.negSucc 236109, Int.negSucc 214766, Int.negSucc 151304, Int.negSucc 156435, Int.ofNat 421161,
    Int.ofNat 281201, Int.negSucc 235393, Int.negSucc 301529, Int.ofNat 51449, Int.ofNat 259353, Int.negSucc 29791, Int.negSucc 146878, Int.ofNat 34950,
    Int.ofNat 53090, Int.negSucc 21333, Int.negSucc 12055, Int.ofNat 7801, Int.ofNat 1431, Int.negSucc 1901, Int.ofNat 62, Int.ofNat 318,
    Int.negSucc 65, Int.negSucc 35, Int.ofNat 14, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 61956, Int.ofNat 59685, Int.negSucc 96105, Int.ofNat 24122, Int.negSucc 15366, Int.negSucc 37251, Int.ofNat 105213, Int.negSucc 102903,
    Int.ofNat 230151, Int.negSucc 143246, Int.ofNat 295177, Int.negSucc 138590, Int.ofNat 231184, Int.negSucc 100697, Int.ofNat 37595, Int.negSucc 56756,
    Int.negSucc 141833, Int.ofNat 9033, Int.negSucc 107042, Int.ofNat 111471, Int.ofNat 67785, Int.ofNat 82063, Int.ofNat 11564, Int.negSucc 127673,
    Int.negSucc 92181, Int.ofNat 13140, Int.ofNat 193636, Int.negSucc 3357, Int.negSucc 178212, Int.ofNat 41431, Int.ofNat 87067, Int.negSucc 38837,
    Int.negSucc 24054, Int.ofNat 18021, Int.ofNat 2993, Int.negSucc 5200, Int.ofNat 384, Int.ofNat 988, Int.negSucc 265, Int.negSucc 116,
    Int.ofNat 63, Int.ofNat 4, Int.negSucc 9, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 54550, Int.ofNat 25426, Int.ofNat 88097, Int.ofNat 30397, Int.ofNat 25817, Int.ofNat 30836, Int.negSucc 71835, Int.ofNat 13890,
    Int.negSucc 181873, Int.negSucc 20541, Int.negSucc 250437, Int.negSucc 38921, Int.negSucc 200732, Int.ofNat 12166, Int.negSucc 1938, Int.ofNat 108318,
    Int.ofNat 207403, Int.ofNat 68444, Int.ofNat 146139, Int.negSucc 166518, Int.negSucc 154182, Int.negSucc 112539, Int.negSucc 93541, Int.ofNat 290772,
    Int.ofNat 198017, Int.negSucc 161007, Int.negSucc 228586, Int.ofNat 44005, Int.ofNat 194224, Int.negSucc 31485, Int.negSucc 106027, Int.ofNat 30206,
    Int.ofNat 36740, Int.negSucc 16693, Int.negSucc 7874, Int.ofNat 5772, Int.ofNat 800, Int.negSucc 1349, Int.ofNat 85, Int.ofNat 217,
    Int.negSucc 51, Int.negSucc 22, Int.ofNat 10, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 38398, Int.ofNat 121326, Int.negSucc 56575, Int.ofNat 73285, Int.ofNat 657, Int.negSucc 17655, Int.ofNat 80660, Int.negSucc 131722,
    Int.ofNat 152483, Int.negSucc 224009, Int.ofNat 174036, Int.negSucc 231958, Int.ofNat 123089, Int.negSucc 124264, Int.ofNat 39423, Int.ofNat 26613,
    Int.ofNat 4474, Int.ofNat 66324, Int.ofNat 14899, Int.negSucc 18262, Int.negSucc 44370, Int.ofNat 13801, Int.negSucc 99539, Int.ofNat 111543,
    Int.ofNat 62750, Int.negSucc 135244, Int.ofNat 60072, Int.ofNat 24689, Int.negSucc 64437, Int.ofNat 37314, Int.ofNat 17381, Int.negSucc 28578,
    Int.ofNat 3556, Int.ofNat 9640, Int.negSucc 4030, Int.negSucc 1668, Int.ofNat 1436, Int.ofNat 40, Int.negSucc 301, Int.ofNat 56,
    Int.ofNat 39, Int.negSucc 16, Int.negSucc 2, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 34615, Int.negSucc 55912, Int.ofNat 56416, Int.negSucc 36545, Int.ofNat 19160, Int.negSucc 1404, Int.negSucc 36350, Int.ofNat 39901,
    Int.negSucc 93239, Int.ofNat 71004, Int.negSucc 121996, Int.ofNat 75817, Int.negSucc 94122, Int.ofNat 53363, Int.negSucc 16452, Int.ofNat 22362,
    Int.ofNat 45072, Int.negSucc 4280, Int.ofNat 23286, Int.negSucc 33335, Int.negSucc 24264, Int.negSucc 31701, Int.ofNat 20566, Int.ofNat 29425,
    Int.ofNat 27564, Int.negSucc 99, Int.negSucc 79038, Int.ofNat 15013, Int.ofNat 66827, Int.negSucc 28240, Int.negSucc 27867, Int.ofNat 19418,
    Int.ofNat 5615, Int.negSucc 7541, Int.ofNat 115, Int.ofNat 1861, Int.negSucc 420, Int.negSucc 289, Int.ofNat 136, Int.ofNat 21,
    Int.negSucc 25, Int.ofNat 1, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_HH_l3b_c5_snd_p2 : List (List Int) := [
  [
    Int.negSucc 6334, Int.ofNat 140353, Int.negSucc 5900, Int.ofNat 96977, Int.ofNat 11520, Int.ofNat 9345, Int.ofNat 29241, Int.negSucc 111184,
    Int.ofNat 30794, Int.negSucc 221020, Int.ofNat 7782, Int.negSucc 239600, Int.negSucc 13291, Int.negSucc 106367, Int.ofNat 29484, Int.ofNat 90827,
    Int.ofNat 134648, Int.ofNat 95978, Int.ofNat 118978, Int.negSucc 127357, Int.negSucc 130153, Int.negSucc 52587, Int.negSucc 166087, Int.ofNat 288353,
    Int.ofNat 180115, Int.negSucc 221073, Int.negSucc 79476, Int.ofNat 39221, Int.ofNat 59697, Int.ofNat 22459, Int.negSucc 51607, Int.negSucc 10197,
    Int.ofNat 27482, Int.negSucc 1067, Int.negSucc 9090, Int.ofNat 2074, Int.ofNat 1920, Int.negSucc 831, Int.negSucc 235, Int.ofNat 195,
    Int.ofNat 4, Int.negSucc 30, Int.ofNat 4, Int.ofNat 3, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5329, Int.negSucc 133608, Int.ofNat 9431, Int.negSucc 102030, Int.ofNat 7193, Int.negSucc 35179, Int.ofNat 9111, Int.ofNat 62921,
    Int.ofNat 21738, Int.ofNat 161187, Int.ofNat 41645, Int.ofNat 191418, Int.ofNat 38756, Int.ofNat 91418, Int.negSucc 32337, Int.negSucc 77252,
    Int.negSucc 142615, Int.negSucc 87656, Int.negSucc 112060, Int.ofNat 117770, Int.ofNat 126966, Int.ofNat 65291, Int.ofNat 138618, Int.negSucc 264959,
    Int.negSucc 167187, Int.ofNat 180549, Int.ofNat 102952, Int.negSucc 23467, Int.negSucc 86542, Int.negSucc 17474, Int.ofNat 63178, Int.ofNat 3378,
    Int.negSucc 29531, Int.ofNat 4013, Int.ofNat 8845, Int.negSucc 2789, Int.negSucc 1681, Int.ofNat 928, Int.ofNat 166, Int.negSucc 197,
    Int.ofNat 7, Int.ofNat 28, Int.negSucc 5, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 21543, Int.ofNat 76896, Int.ofNat 33948, Int.ofNat 65093, Int.ofNat 6127, Int.ofNat 35565, Int.negSucc 40410, Int.negSucc 15408,
    Int.negSucc 98871, Int.negSucc 73433, Int.negSucc 143427, Int.negSucc 93133, Int.negSucc 123112, Int.negSucc 25701, Int.ofNat 3183, Int.ofNat 85219,
    Int.ofNat 163813, Int.ofNat 58784, Int.ofNat 136640, Int.negSucc 140670, Int.negSucc 120044, Int.negSucc 77328, Int.negSucc 120946, Int.ofNat 257664,
    Int.ofNat 165589, Int.negSucc 148323, Int.negSucc 149471, Int.ofNat 19456, Int.ofNat 131870, Int.negSucc 1128, Int.negSucc 81009, Int.ofNat 11489,
    Int.ofNat 31825, Int.negSucc 9743, Int.negSucc 7978, Int.ofNat 4091, Int.ofNat 1160, Int.negSucc 1087, Int.negSucc 29, Int.ofNat 196,
    Int.negSucc 29, Int.negSucc 23, Int.ofNat 8, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 24697, Int.negSucc 127847, Int.negSucc 38228, Int.negSucc 105408, Int.negSucc 4130, Int.negSucc 51774, Int.ofNat 53307, Int.ofNat 37734,
    Int.ofNat 125739, Int.ofNat 138578, Int.ofNat 179336, Int.ofNat 176323, Int.ofNat 146309, Int.ofNat 68820, Int.negSucc 26515, Int.negSucc 122143,
    Int.negSucc 235530, Int.negSucc 109719, Int.negSucc 174925, Int.ofNat 189677, Int.ofNat 190673, Int.ofNat 118403, Int.ofNat 165754, Int.negSucc 379995,
    Int.negSucc 247600, Int.ofNat 233954, Int.ofNat 214979, Int.negSucc 40117, Int.negSucc 183477, Int.ofNat 2267, Int.ofNat 113477, Int.negSucc 14394,
    Int.negSucc 45578, Int.ofNat 12930, Int.ofNat 11815, Int.negSucc 5631, Int.negSucc 1837, Int.ofNat 1542, Int.ofNat 85, Int.negSucc 287,
    Int.ofNat 36, Int.ofNat 36, Int.negSucc 11, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 32527, Int.negSucc 55646, Int.ofNat 44798, Int.negSucc 19576, Int.negSucc 12932, Int.ofNat 45368, Int.negSucc 95524, Int.ofNat 120164,
    Int.negSucc 174114, Int.ofNat 171678, Int.negSucc 204514, Int.ofNat 164492, Int.negSucc 150826, Int.ofNat 92121, Int.negSucc 31689, Int.ofNat 2113,
    Int.ofNat 60394, Int.negSucc 39880, Int.ofNat 46234, Int.negSucc 37214, Int.negSucc 1932, Int.negSucc 40441, Int.ofNat 31925, Int.negSucc 279,
    Int.ofNat 4188, Int.ofNat 73362, Int.negSucc 104011, Int.negSucc 29592, Int.ofNat 107777, Int.negSucc 24182, Int.negSucc 49405, Int.ofNat 26734,
    Int.ofNat 10929, Int.negSucc 11854, Int.negSucc 112, Int.ofNat 3100, Int.negSucc 701, Int.negSucc 493, Int.ofNat 241, Int.ofNat 35,
    Int.negSucc 46, Int.ofNat 4, Int.ofNat 5, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 41896, Int.ofNat 12264, Int.negSucc 64523, Int.negSucc 5852, Int.negSucc 8340, Int.negSucc 34327, Int.ofNat 76510, Int.negSucc 58704,
    Int.ofNat 166278, Int.negSucc 64763, Int.ofNat 214981, Int.negSucc 53704, Int.ofNat 168127, Int.negSucc 48374, Int.ofNat 16965, Int.negSucc 55866,
    Int.negSucc 130159, Int.negSucc 14919, Int.negSucc 96120, Int.ofNat 101522, Int.ofNat 76615, Int.ofNat 72818, Int.ofNat 35426, Int.negSucc 146174,
    Int.negSucc 100935, Int.ofNat 48663, Int.ofNat 158855, Int.negSucc 8457, Int.negSucc 143819, Int.ofNat 25829, Int.ofNat 74587, Int.negSucc 26624,
    Int.negSucc 23182, Int.ofNat 13501, Int.ofNat 3998, Int.negSucc 4241, Int.negSucc 94, Int.ofNat 891, Int.negSucc 148, Int.negSucc 124,
    Int.ofNat 45, Int.ofNat 9, Int.negSucc 7, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 25488, Int.negSucc 151675, Int.ofNat 32198, Int.negSucc 91722, Int.negSucc 19766, Int.ofNat 24297, Int.negSucc 88156, Int.ofNat 174606,
    Int.negSucc 140738, Int.ofNat 301137, Int.negSucc 142149, Int.ofNat 312724, Int.negSucc 90968, Int.ofNat 152728, Int.negSucc 49169, Int.negSucc 75539,
    Int.negSucc 73126, Int.negSucc 111580, Int.negSucc 63354, Int.ofNat 79557, Int.ofNat 111959, Int.ofNat 19763, Int.ofNat 154875, Int.negSucc 242254,
    Int.negSucc 150015, Int.ofNat 237449, Int.ofNat 954, Int.negSucc 57227, Int.ofNat 20586, Int.negSucc 32153, Int.ofNat 10118, Int.ofNat 25444,
    Int.negSucc 15468, Int.negSucc 6840, Int.ofNat 7442, Int.ofNat 321, Int.negSucc 2058, Int.ofNat 363, Int.ofNat 357, Int.negSucc 139,
    Int.negSucc 34, Int.ofNat 28, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 33184, Int.ofNat 183756, Int.negSucc 50366, Int.ofNat 125489, Int.negSucc 5723, Int.ofNat 9824, Int.ofNat 54019, Int.negSucc 146441,
    Int.ofNat 102319, Int.negSucc 288638, Int.ofNat 110647, Int.negSucc 320862, Int.ofNat 80584, Int.negSucc 170518, Int.ofNat 65565, Int.ofNat 71630,
    Int.ofNat 99945, Int.ofNat 125053, Int.ofNat 68812, Int.negSucc 83102, Int.negSucc 131499, Int.negSucc 40814, Int.negSucc 154660, Int.ofNat 264131,
    Int.ofNat 164706, Int.negSucc 233066, Int.negSucc 30112, Int.ofNat 44628, Int.ofNat 10126, Int.ofNat 35454, Int.negSucc 28363, Int.negSucc 23013,
    Int.ofNat 22110, Int.ofNat 4625, Int.negSucc 8947, Int.ofNat 556, Int.ofNat 2237, Int.negSucc 581, Int.negSucc 350, Int.ofNat 175,
    Int.ofNat 26, Int.negSucc 32, Int.ofNat 1, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c5_snd_p3 : List (List Int) := [
  [
    Int.ofNat 10993, Int.negSucc 87035, Int.ofNat 18359, Int.negSucc 65011, Int.ofNat 8529, Int.negSucc 19690, Int.negSucc 3294, Int.ofNat 44575,
    Int.negSucc 9727, Int.ofNat 106826, Int.negSucc 5961, Int.ofNat 125310, Int.negSucc 1845, Int.ofNat 64598, Int.negSucc 23270, Int.negSucc 37534,
    Int.negSucc 68545, Int.negSucc 51293, Int.negSucc 54583, Int.ofNat 56329, Int.ofNat 66060, Int.ofNat 29621, Int.ofNat 79861, Int.negSucc 139962,
    Int.negSucc 86673, Int.ofNat 100949, Int.ofNat 39403, Int.negSucc 10697, Int.negSucc 32494, Int.negSucc 15666, Int.ofNat 28388, Int.ofNat 6254,
    Int.negSucc 14985, Int.ofNat 473, Int.ofNat 4913, Int.negSucc 1106, Int.negSucc 1029, Int.ofNat 445, Int.ofNat 124, Int.negSucc 104,
    Int.negSucc 1, Int.ofNat 16, Int.negSucc 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1504, Int.ofNat 140676, Int.ofNat 1423, Int.ofNat 108726, Int.negSucc 4596, Int.ofNat 39503, Int.negSucc 19139, Int.negSucc 65071,
    Int.negSucc 45128, Int.negSucc 173421, Int.negSucc 71383, Int.negSucc 210005, Int.negSucc 58150, Int.negSucc 100282, Int.ofNat 40796, Int.ofNat 92865,
    Int.ofNat 173122, Int.ofNat 107663, Int.ofNat 123190, Int.negSucc 136331, Int.negSucc 157094, Int.negSucc 85653, Int.negSucc 145643, Int.ofNat 309464,
    Int.ofNat 199415, Int.negSucc 210879, Int.negSucc 138779, Int.ofNat 35747, Int.ofNat 114196, Int.ofNat 10993, Int.negSucc 77796, Int.ofNat 1054,
    Int.ofNat 34686, Int.negSucc 6273, Int.negSucc 10024, Int.ofNat 3570, Int.ofNat 1831, Int.negSucc 1117, Int.negSucc 164, Int.ofNat 229,
    Int.negSucc 13, Int.negSucc 32, Int.ofNat 7, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6190, Int.ofNat 88978, Int.ofNat 1218, Int.ofNat 43646, Int.ofNat 38153, Int.negSucc 43047, Int.ofNat 84480, Int.negSucc 152904,
    Int.ofNat 115132, Int.negSucc 240467, Int.ofNat 105277, Int.negSucc 237145, Int.ofNat 59409, Int.negSucc 104384, Int.ofNat 29961, Int.ofNat 71401,
    Int.ofNat 56229, Int.ofNat 87716, Int.ofNat 49492, Int.negSucc 69779, Int.negSucc 91175, Int.negSucc 14269, Int.negSucc 117574, Int.ofNat 195189,
    Int.ofNat 124146, Int.negSucc 202584, Int.negSucc 6775, Int.ofNat 63456, Int.negSucc 17549, Int.ofNat 14695, Int.negSucc 4162, Int.negSucc 16712,
    Int.ofNat 9923, Int.ofNat 4935, Int.negSucc 5121, Int.negSucc 320, Int.ofNat 1470, Int.negSucc 237, Int.negSucc 263, Int.ofNat 97,
    Int.ofNat 26, Int.negSucc 20, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 34666, Int.negSucc 146974, Int.ofNat 49484, Int.negSucc 90551, Int.negSucc 6318, Int.ofNat 18427, Int.negSucc 83022, Int.ofNat 159769,
    Int.negSucc 149656, Int.ofNat 280702, Int.negSucc 167634, Int.ofNat 298610, Int.negSucc 123075, Int.ofNat 159656, Int.negSucc 60882, Int.negSucc 51701,
    Int.negSucc 43167, Int.negSucc 108407, Int.negSucc 23972, Int.ofNat 41239, Int.ofNat 94464, Int.ofNat 11988, Int.ofNat 118483, Int.negSucc 186288,
    Int.negSucc 115748, Int.ofNat 200821, Int.negSucc 22155, Int.negSucc 50407, Int.ofNat 40584, Int.negSucc 32223, Int.negSucc 2962, Int.ofNat 26989,
    Int.negSucc 10074, Int.negSucc 8372, Int.ofNat 6041, Int.ofNat 1004, Int.negSucc 1847, Int.ofNat 176, Int.ofNat 350, Int.negSucc 104,
    Int.negSucc 39, Int.ofNat 23, Int.ofNat 1, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 26974, Int.ofNat 123680, Int.negSucc 39155, Int.ofNat 79078, Int.ofNat 2317, Int.negSucc 7614, Int.ofNat 58774, Int.negSucc 121044,
    Int.ofNat 106474, Int.negSucc 219224, Int.ofNat 116996, Int.negSucc 234967, Int.ofNat 83361, Int.negSucc 123740, Int.ofNat 44887, Int.ofNat 45085,
    Int.ofNat 46546, Int.ofNat 84235, Int.ofNat 34259, Int.negSucc 44690, Int.negSucc 78820, Int.negSucc 13743, Int.negSucc 105501, Int.ofNat 163454,
    Int.ofNat 100500, Int.negSucc 162127, Int.ofNat 7634, Int.ofNat 35013, Int.negSucc 20676, Int.ofNat 27578, Int.negSucc 5070, Int.negSucc 20639,
    Int.ofNat 10796, Int.ofNat 5737, Int.negSucc 5430, Int.negSucc 420, Int.ofNat 1536, Int.negSucc 234, Int.negSucc 272, Int.ofNat 98,
    Int.ofNat 27, Int.negSucc 20, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 24366, Int.negSucc 204965, Int.ofNat 36943, Int.negSucc 144808, Int.ofNat 4770, Int.negSucc 22763, Int.negSucc 35416, Int.ofNat 147201,
    Int.negSucc 61758, Int.ofNat 308039, Int.negSucc 57242, Int.ofNat 350152, Int.negSucc 40694, Int.ofNat 181802, Int.negSucc 73011, Int.negSucc 98623,
    Int.negSucc 155482, Int.negSucc 150929, Int.negSucc 103586, Int.ofNat 123691, Int.ofNat 177186, Int.ofNat 72076, Int.ofNat 182075, Int.negSucc 346223,
    Int.negSucc 220163, Int.ofNat 281460, Int.ofNat 87501, Int.negSucc 55758, Int.negSucc 58512, Int.negSucc 30527, Int.ofNat 56122, Int.ofNat 17137,
    Int.negSucc 32442, Int.negSucc 847, Int.ofNat 11410, Int.negSucc 1994, Int.negSucc 2568, Int.ofNat 944, Int.ofNat 350, Int.negSucc 238,
    Int.negSucc 15, Int.ofNat 39, Int.negSucc 4, Int.negSucc 4, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 20635, Int.negSucc 51651, Int.negSucc 44557, Int.negSucc 21230, Int.negSucc 51374, Int.ofNat 38505, Int.negSucc 52222, Int.ofNat 116616,
    Int.negSucc 34676, Int.ofNat 179612, Int.ofNat 2690, Int.ofNat 170838, Int.ofNat 29696, Int.ofNat 54500, Int.negSucc 7776, Int.negSucc 92072,
    Int.negSucc 99943, Int.negSucc 75294, Int.negSucc 88529, Int.ofNat 109852, Int.ofNat 106545, Int.ofNat 37866, Int.ofNat 118788, Int.negSucc 229898,
    Int.negSucc 149931, Int.ofNat 200994, Int.ofNat 71154, Int.negSucc 65919, Int.negSucc 41645, Int.ofNat 2656, Int.ofNat 31617, Int.ofNat 1954,
    Int.negSucc 16658, Int.ofNat 1473, Int.ofNat 5587, Int.negSucc 1411, Int.negSucc 1205, Int.ofNat 538, Int.ofNat 152, Int.negSucc 126,
    Int.negSucc 3, Int.ofNat 20, Int.negSucc 2, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 21959, Int.ofNat 182413, Int.negSucc 26646, Int.ofNat 115271, Int.ofNat 20716, Int.negSucc 17131, Int.ofNat 81409, Int.negSucc 193926,
    Int.ofNat 124866, Int.negSucc 350446, Int.ofNat 121812, Int.negSucc 375340, Int.ofNat 81575, Int.negSucc 187103, Int.ofNat 70790, Int.ofNat 101127,
    Int.ofNat 120294, Int.ofNat 153509, Int.ofNat 78988, Int.negSucc 107404, Int.negSucc 165375, Int.negSucc 50365, Int.negSucc 176531, Int.ofNat 324063,
    Int.ofNat 207226, Int.negSucc 300854, Int.negSucc 47893, Int.ofNat 78634, Int.ofNat 13270, Int.ofNat 27685, Int.negSucc 30335, Int.negSucc 22697,
    Int.ofNat 23956, Int.ofNat 4730, Int.negSucc 9841, Int.ofNat 645, Int.ofNat 2495, Int.negSucc 648, Int.negSucc 397, Int.ofNat 196,
    Int.ofNat 31, Int.negSucc 36, Int.ofNat 1, Int.ofNat 4, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c5_snd_p4 : List (List Int) := [
  [
    Int.ofNat 33790, Int.negSucc 97956, Int.ofNat 52317, Int.negSucc 62182, Int.ofNat 8673, Int.ofNat 6242, Int.negSucc 53913, Int.ofNat 94001,
    Int.negSucc 113821, Int.ofNat 169044, Int.negSucc 139575, Int.ofNat 183818, Int.negSucc 109831, Int.ofNat 108588, Int.negSucc 44332, Int.negSucc 12145,
    Int.ofNat 886, Int.negSucc 60942, Int.ofNat 9718, Int.negSucc 2718, Int.ofNat 38886, Int.negSucc 5294, Int.ofNat 57212, Int.negSucc 72737,
    Int.negSucc 42661, Int.ofNat 96730, Int.negSucc 44605, Int.negSucc 20370, Int.ofNat 49888, Int.negSucc 26592, Int.negSucc 14785, Int.ofNat 21437,
    Int.negSucc 1937, Int.negSucc 7490, Int.ofNat 2878, Int.ofNat 1370, Int.negSucc 1075, Int.negSucc 58, Int.ofNat 233, Int.negSucc 38,
    Int.negSucc 31, Int.ofNat 12, Int.ofNat 2, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 25780, Int.ofNat 143987, Int.negSucc 40510, Int.ofNat 100949, Int.negSucc 9592, Int.ofNat 14669, Int.ofNat 32021, Int.negSucc 103744,
    Int.ofNat 66327, Int.negSucc 214422, Int.ofNat 74370, Int.negSucc 244154, Int.ofNat 58410, Int.negSucc 133539, Int.ofNat 55150, Int.ofNat 53511,
    Int.ofNat 82310, Int.ofNat 99941, Int.ofNat 50039, Int.negSucc 62193, Int.negSucc 106218, Int.negSucc 37563, Int.negSucc 112917, Int.ofNat 204400,
    Int.ofNat 128691, Int.negSucc 176071, Int.negSucc 32369, Int.ofNat 33215, Int.ofNat 16241, Int.ofNat 25706, Int.negSucc 25852, Int.negSucc 16067,
    Int.ofNat 18129, Int.ofNat 2795, Int.negSucc 7039, Int.ofNat 648, Int.ofNat 1713, Int.negSucc 489, Int.negSucc 260, Int.ofNat 140,
    Int.ofNat 18, Int.negSucc 24, Int.ofNat 1, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 24045, Int.ofNat 65519, Int.ofNat 50127, Int.ofNat 32404, Int.ofNat 53068, Int.negSucc 33619, Int.ofNat 47188, Int.negSucc 121922,
    Int.ofNat 20766, Int.negSucc 195918, Int.negSucc 23839, Int.negSucc 190389, Int.negSucc 48183, Int.negSucc 60821, Int.ofNat 9186, Int.ofNat 107079,
    Int.ofNat 127346, Int.ofNat 86757, Int.ofNat 110884, Int.negSucc 133473, Int.negSucc 127861, Int.negSucc 50800, Int.negSucc 139882, Int.ofNat 274874,
    Int.ofNat 178940, Int.negSucc 228738, Int.negSucc 95596, Int.ofNat 70526, Int.ofNat 62631, Int.negSucc 2766, Int.negSucc 44711, Int.negSucc 347,
    Int.ofNat 21939, Int.negSucc 2961, Int.negSucc 6957, Int.ofNat 2063, Int.ofNat 1418, Int.negSucc 717, Int.negSucc 162, Int.ofNat 159,
    Int.negSucc 0, Int.negSucc 24, Int.ofNat 4, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 21905, Int.negSucc 306465, Int.ofNat 23631, Int.negSucc 203054, Int.negSucc 30419, Int.ofNat 4499, Int.negSucc 94615, Int.ofNat 288606,
    Int.negSucc 129102, Int.ofNat 548693, Int.negSucc 105394, Int.ofNat 599001, Int.negSucc 61948, Int.ofNat 292407, Int.negSucc 111949, Int.negSucc 188749,
    Int.negSucc 258877, Int.negSucc 260357, Int.negSucc 175188, Int.ofNat 221877, Int.ofNat 307178, Int.ofNat 116808, Int.ofNat 310073, Int.negSucc 601269,
    Int.negSucc 386705, Int.ofNat 514319, Int.ofNat 149546, Int.negSucc 127390, Int.negSucc 88072, Int.negSucc 37745, Int.ofNat 85568, Int.ofNat 26543,
    Int.negSucc 50996, Int.negSucc 1811, Int.ofNat 18359, Int.negSucc 3029, Int.negSucc 4222, Int.ofNat 1496, Int.ofNat 594, Int.negSucc 386,
    Int.negSucc 31, Int.ofNat 65, Int.negSucc 6, Int.negSucc 7, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 58511, Int.ofNat 31849, Int.negSucc 102662, Int.ofNat 27180, Int.negSucc 58722, Int.ofNat 21197, Int.ofNat 14461, Int.ofNat 17631,
    Int.ofNat 105619, Int.ofNat 13663, Int.ofNat 178661, Int.negSucc 6306, Int.ofNat 171179, Int.negSucc 55750, Int.ofNat 40309, Int.negSucc 94723,
    Int.negSucc 133673, Int.negSucc 19141, Int.negSucc 130537, Int.ofNat 142247, Int.ofNat 86171, Int.ofNat 57258, Int.ofNat 86996, Int.negSucc 204025,
    Int.negSucc 136182, Int.ofNat 124492, Int.ofNat 145421, Int.negSucc 43194, Int.negSucc 120423, Int.ofNat 28112, Int.ofNat 64143, Int.negSucc 22142,
    Int.negSucc 21431, Int.ofNat 11227, Int.ofNat 4282, Int.negSucc 3692, Int.negSucc 325, Int.ofNat 828, Int.negSucc 85, Int.negSucc 127,
    Int.ofNat 35, Int.ofNat 12, Int.negSucc 6, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 11486, Int.ofNat 236288, Int.ofNat 30554, Int.ofNat 156800, Int.ofNat 48017, Int.negSucc 5547, Int.ofNat 57782, Int.negSucc 232445,
    Int.ofNat 36129, Int.negSucc 443415, Int.negSucc 18141, Int.negSucc 480271, Int.negSucc 40871, Int.negSucc 212262, Int.ofNat 76286, Int.ofNat 199414,
    Int.ofNat 284835, Int.ofNat 225793, Int.ofNat 205124, Int.negSucc 250344, Int.negSucc 299457, Int.negSucc 131495, Int.negSucc 288781, Int.ofNat 593562,
    Int.ofNat 385708, Int.negSucc 477021, Int.negSucc 206505, Int.ofNat 123903, Int.ofNat 143018, Int.ofNat 14580, Int.negSucc 107045, Int.negSucc 8358,
    Int.ofNat 53702, Int.negSucc 5154, Int.negSucc 17288, Int.ofNat 4605, Int.ofNat 3587, Int.negSucc 1688, Int.negSucc 428, Int.ofNat 385,
    Int.ofNat 4, Int.negSucc 59, Int.ofNat 9, Int.ofNat 6, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 41456, Int.negSucc 61768, Int.ofNat 69480, Int.negSucc 42215, Int.ofNat 29770, Int.negSucc 5820, Int.negSucc 31815, Int.ofNat 39761,
    Int.negSucc 100572, Int.ofNat 80338, Int.negSucc 146365, Int.ofNat 98443, Int.negSucc 131560, Int.ofNat 82475, Int.negSucc 44433, Int.ofNat 34639,
    Int.ofNat 57033, Int.negSucc 27963, Int.ofNat 67708, Int.negSucc 66001, Int.negSucc 12629, Int.negSucc 23840, Int.negSucc 15195, Int.ofNat 51035,
    Int.ofNat 35335, Int.negSucc 2355, Int.negSucc 80774, Int.ofNat 4291, Int.ofNat 75052, Int.negSucc 22914, Int.negSucc 34841, Int.ofNat 19408,
    Int.ofNat 8366, Int.negSucc 8408, Int.negSucc 452, Int.ofNat 2256, Int.negSucc 389, Int.negSucc 385, Int.ofNat 153, Int.ofNat 35,
    Int.negSucc 31, Int.ofNat 0, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 24185, Int.negSucc 113301, Int.negSucc 45800, Int.negSucc 77332, Int.negSucc 35597, Int.negSucc 1473, Int.negSucc 10577, Int.ofNat 108599,
    Int.ofNat 34522, Int.ofNat 214336, Int.ofNat 84682, Int.ofNat 232192, Int.ofNat 85272, Int.ofNat 88522, Int.negSucc 28224, Int.negSucc 129131,
    Int.negSucc 195201, Int.negSucc 120904, Int.negSucc 147565, Int.ofNat 173225, Int.ofNat 182802, Int.ofNat 91779, Int.ofNat 170080, Int.negSucc 367708,
    Int.negSucc 240568, Int.ofNat 273744, Int.ofNat 162841, Int.negSucc 71364, Int.negSucc 123503, Int.ofNat 2271, Int.ofNat 81239, Int.negSucc 4944,
    Int.negSucc 35957, Int.ofNat 7350, Int.ofNat 10402, Int.negSucc 3867, Int.negSucc 1907, Int.ofNat 1190, Int.ofNat 172, Int.negSucc 244,
    Int.ofNat 13, Int.ofNat 34, Int.negSucc 7, Int.negSucc 3, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c5_snd_p5 : List (List Int) := [
  [
    Int.negSucc 13648, Int.ofNat 39769, Int.negSucc 22064, Int.ofNat 26816, Int.negSucc 6940, Int.ofNat 1511, Int.ofNat 15325, Int.negSucc 32234,
    Int.ofNat 38028, Int.negSucc 63410, Int.ofNat 50751, Int.negSucc 73482, Int.ofNat 44956, Int.negSucc 47315, Int.ofNat 23584, Int.ofNat 2997,
    Int.ofNat 1856, Int.ofNat 29519, Int.negSucc 10983, Int.ofNat 5637, Int.negSucc 20411, Int.negSucc 2896, Int.negSucc 14305, Int.ofNat 27520,
    Int.ofNat 17759, Int.negSucc 36931, Int.ofNat 11404, Int.ofNat 9609, Int.negSucc 15173, Int.ofNat 8325, Int.ofNat 4176, Int.negSucc 7244,
    Int.ofNat 1085, Int.ofNat 2541, Int.negSucc 1145, Int.negSucc 445, Int.ofNat 410, Int.ofNat 8, Int.negSucc 87, Int.ofNat 16,
    Int.ofNat 11, Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 16204, Int.ofNat 39177, Int.ofNat 28659, Int.ofNat 28190, Int.ofNat 16619, Int.ofNat 3781, Int.negSucc 5477, Int.negSucc 33685,
    Int.negSucc 36507, Int.negSucc 71425, Int.negSucc 64224, Int.negSucc 77955, Int.negSucc 59365, Int.negSucc 23479, Int.ofNat 5467, Int.ofNat 58201,
    Int.ofNat 92806, Int.ofNat 45712, Int.ofNat 72955, Int.negSucc 82741, Int.negSucc 78859, Int.negSucc 44038, Int.negSucc 72121, Int.ofNat 161369,
    Int.ofNat 105902, Int.negSucc 111188, Int.negSucc 84005, Int.ofNat 28100, Int.ofNat 67262, Int.negSucc 4478, Int.negSucc 41470, Int.ofNat 5714,
    Int.ofNat 16937, Int.negSucc 4745, Int.negSucc 4501, Int.ofNat 2080, Int.ofNat 730, Int.negSucc 579, Int.negSucc 42, Int.ofNat 110,
    Int.negSucc 12, Int.negSucc 14, Int.ofNat 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 207, Int.negSucc 15404, Int.ofNat 68, Int.negSucc 10933, Int.negSucc 763, Int.negSucc 1590, Int.negSucc 1364, Int.ofNat 11962,
    Int.negSucc 817, Int.ofNat 25458, Int.ofNat 664, Int.ofNat 29539, Int.negSucc 32, Int.ofNat 15175, Int.negSucc 7270, Int.negSucc 10282,
    Int.negSucc 16614, Int.negSucc 15357, Int.negSucc 8552, Int.ofNat 11965, Int.ofNat 18930, Int.ofNat 9109, Int.ofNat 13721, Int.negSucc 33281,
    Int.negSucc 22138, Int.ofNat 26894, Int.ofNat 13053, Int.negSucc 7342, Int.negSucc 8986, Int.negSucc 557, Int.ofNat 6433, Int.ofNat 354,
    Int.negSucc 3165, Int.ofNat 333, Int.ofNat 1013, Int.negSucc 273, Int.negSucc 210, Int.ofNat 99, Int.ofNat 25, Int.negSucc 22,
    Int.negSucc 0, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 6170, Int.negSucc 11001, Int.negSucc 10609, Int.negSucc 8410, Int.negSucc 5226, Int.negSucc 2286, Int.ofNat 4096, Int.ofNat 7692,
    Int.ofNat 16315, Int.ofNat 18227, Int.ofNat 26374, Int.ofNat 20180, Int.ofNat 23771, Int.ofNat 4446, Int.negSucc 246, Int.negSucc 18968,
    Int.negSucc 31535, Int.negSucc 13010, Int.negSucc 25638, Int.ofNat 28234, Int.ofNat 24981, Int.ofNat 14925, Int.ofNat 23162, Int.negSucc 52156,
    Int.negSucc 34175, Int.ofNat 33736, Int.ofNat 29567, Int.negSucc 7942, Int.negSucc 24479, Int.ofNat 1903, Int.ofNat 14708, Int.negSucc 2506,
    Int.negSucc 5769, Int.ofNat 1842, Int.ofNat 1458, Int.negSucc 754, Int.negSucc 216, Int.ofNat 200, Int.ofNat 6, Int.negSucc 36,
    Int.ofNat 5, Int.ofNat 4, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1963, Int.ofNat 4020, Int.ofNat 3257, Int.ofNat 3258, Int.ofNat 1223, Int.ofNat 1328, Int.negSucc 2144, Int.negSucc 2049,
    Int.negSucc 6265, Int.negSucc 5953, Int.negSucc 9204, Int.negSucc 7266, Int.negSucc 7501, Int.negSucc 2369, Int.ofNat 1085, Int.ofNat 6115,
    Int.ofNat 10887, Int.ofNat 5307, Int.ofNat 7482, Int.negSucc 8763, Int.negSucc 9212, Int.negSucc 5738, Int.negSucc 6616, Int.ofNat 17435,
    Int.ofNat 11674, Int.negSucc 11321, Int.negSucc 10750, Int.ofNat 2957, Int.ofNat 8773, Int.negSucc 921, Int.negSucc 5140, Int.ofNat 982,
    Int.ofNat 1981, Int.negSucc 664, Int.negSucc 494, Int.ofNat 264, Int.ofNat 72, Int.negSucc 69, Int.negSucc 2, Int.ofNat 12,
    Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1328, Int.ofNat 2926, Int.ofNat 2272, Int.ofNat 2268, Int.ofNat 1070, Int.ofNat 731, Int.negSucc 1027, Int.negSucc 1746,
    Int.negSucc 3813, Int.negSucc 4344, Int.negSucc 6154, Int.negSucc 4851, Int.negSucc 5600, Int.negSucc 1111, Int.ofNat 5, Int.ofNat 4428,
    Int.ofNat 7492, Int.ofNat 2962, Int.ofNat 6295, Int.negSucc 6765, Int.negSucc 5799, Int.negSucc 3462, Int.negSucc 5758, Int.ofNat 12407,
    Int.ofNat 8055, Int.negSucc 7875, Int.negSucc 6855, Int.ofNat 1640, Int.ofNat 5766, Int.negSucc 287, Int.negSucc 3520, Int.ofNat 537,
    Int.ofNat 1395, Int.negSucc 426, Int.negSucc 355, Int.ofNat 179, Int.ofNat 53, Int.negSucc 48, Int.negSucc 1, Int.ofNat 8,
    Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1020, Int.negSucc 753, Int.negSucc 1648, Int.negSucc 785, Int.negSucc 480, Int.negSucc 667, Int.ofNat 1370, Int.negSucc 174,
    Int.ofNat 3495, Int.ofNat 628, Int.ofNat 4883, Int.ofNat 985, Int.ofNat 4001, Int.negSucc 176, Int.ofNat 101, Int.negSucc 2212,
    Int.negSucc 4215, Int.negSucc 1324, Int.negSucc 3173, Int.ofNat 3491, Int.ofNat 3059, Int.ofNat 2192, Int.ofNat 2200, Int.negSucc 6041,
    Int.negSucc 4048, Int.ofNat 3332, Int.ofNat 4472, Int.negSucc 777, Int.negSucc 3845, Int.ofNat 509, Int.ofNat 2147, Int.negSucc 553,
    Int.negSucc 761, Int.ofNat 323, Int.ofNat 168, Int.negSucc 115, Int.negSucc 18, Int.ofNat 27, Int.negSucc 1, Int.negSucc 4,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 49, Int.negSucc 823, Int.negSucc 105, Int.negSucc 590, Int.negSucc 105, Int.negSucc 105, Int.negSucc 51, Int.ofNat 586,
    Int.ofNat 117, Int.ofNat 1238, Int.ofNat 368, Int.ofNat 1356, Int.ofNat 426, Int.ofNat 535, Int.negSucc 122, Int.negSucc 678,
    Int.negSucc 1077, Int.negSucc 599, Int.negSucc 946, Int.ofNat 1001, Int.ofNat 934, Int.ofNat 449, Int.ofNat 1117, Int.negSucc 2065,
    Int.negSucc 1304, Int.ofNat 1461, Int.ofNat 784, Int.negSucc 256, Int.negSucc 637, Int.negSucc 90, Int.ofNat 458, Int.ofNat 12,
    Int.negSucc 213, Int.ofNat 32, Int.ofNat 63, Int.negSucc 20, Int.negSucc 11, Int.ofNat 6, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c5_snd_p6 : List (List Int) := [
  [
    Int.ofNat 290, Int.ofNat 127, Int.ofNat 460, Int.ofNat 176, Int.ofNat 104, Int.ofNat 223, Int.negSucc 451, Int.ofNat 191,
    Int.negSucc 1074, Int.ofNat 60, Int.negSucc 1465, Int.negSucc 26, Int.negSucc 1198, Int.ofNat 178, Int.negSucc 91, Int.ofNat 554,
    Int.ofNat 1121, Int.ofNat 250, Int.ofNat 886, Int.negSucc 936, Int.negSucc 738, Int.negSucc 577, Int.negSucc 546, Int.ofNat 1506,
    Int.ofNat 1005, Int.negSucc 727, Int.negSucc 1220, Int.ofNat 134, Int.ofNat 1081, Int.negSucc 142, Int.negSucc 595, Int.ofNat 165,
    Int.ofNat 204, Int.negSucc 94, Int.negSucc 42, Int.ofNat 32, Int.ofNat 3, Int.negSucc 7, Int.ofNat 0, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 75, Int.ofNat 231, Int.negSucc 114, Int.ofNat 145, Int.negSucc 12, Int.negSucc 17, Int.ofNat 131, Int.negSucc 224,
    Int.ofNat 264, Int.negSucc 395, Int.ofNat 311, Int.negSucc 419, Int.ofNat 228, Int.negSucc 234, Int.ofNat 81, Int.ofNat 39,
    Int.ofNat 9, Int.ofNat 124, Int.ofNat 18, Int.negSucc 23, Int.negSucc 82, Int.ofNat 19, Int.negSucc 170, Int.ofNat 194,
    Int.ofNat 109, Int.negSucc 233, Int.ofNat 104, Int.ofNat 37, Int.negSucc 110, Int.ofNat 69, Int.ofNat 28, Int.negSucc 51,
    Int.ofNat 7, Int.ofNat 17, Int.negSucc 7, Int.negSucc 2, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 48, Int.negSucc 33, Int.negSucc 74, Int.negSucc 42, Int.negSucc 9, Int.negSucc 51, Int.ofNat 90, Int.negSucc 46,
    Int.ofNat 203, Int.negSucc 20, Int.ofNat 272, Int.negSucc 1, Int.ofNat 221, Int.negSucc 33, Int.ofNat 18, Int.negSucc 96,
    Int.negSucc 206, Int.negSucc 39, Int.negSucc 168, Int.ofNat 171, Int.ofNat 129, Int.ofNat 104, Int.ofNat 104, Int.negSucc 272,
    Int.negSucc 179, Int.ofNat 121, Int.ofNat 220, Int.negSucc 13, Int.negSucc 200, Int.ofNat 21, Int.ofNat 111, Int.negSucc 29,
    Int.negSucc 38, Int.ofNat 17, Int.ofNat 8, Int.negSucc 6, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 30, Int.negSucc 56, Int.ofNat 46, Int.negSucc 31, Int.ofNat 6, Int.ofNat 14, Int.negSucc 52, Int.ofNat 68,
    Int.negSucc 111, Int.ofNat 110, Int.negSucc 139, Int.ofNat 114, Int.negSucc 108, Int.ofNat 72, Int.negSucc 28, Int.ofNat 9,
    Int.ofNat 39, Int.negSucc 27, Int.ofNat 32, Int.negSucc 30, Int.negSucc 2, Int.negSucc 24, Int.ofNat 21, Int.ofNat 3,
    Int.ofNat 6, Int.ofNat 37, Int.negSucc 71, Int.negSucc 8, Int.ofNat 69, Int.negSucc 22, Int.negSucc 30, Int.ofNat 19,
    Int.ofNat 5, Int.negSucc 8, Int.ofNat 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2, Int.ofNat 11, Int.ofNat 3, Int.ofNat 10, Int.negSucc 1, Int.ofNat 8, Int.negSucc 9, Int.ofNat 2,
    Int.negSucc 17, Int.negSucc 4, Int.negSucc 23, Int.negSucc 8, Int.negSucc 18, Int.negSucc 2, Int.ofNat 0, Int.ofNat 10,
    Int.ofNat 23, Int.ofNat 6, Int.ofNat 19, Int.negSucc 18, Int.negSucc 15, Int.negSucc 11, Int.negSucc 15, Int.ofNat 33,
    Int.ofNat 21, Int.negSucc 16, Int.negSucc 21, Int.ofNat 0, Int.ofNat 20, Int.ofNat 0, Int.negSucc 12, Int.ofNat 1,
    Int.ofNat 4, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6, Int.ofNat 10, Int.negSucc 9, Int.ofNat 5, Int.negSucc 0, Int.negSucc 3, Int.ofNat 11, Int.negSucc 14,
    Int.ofNat 24, Int.negSucc 23, Int.ofNat 30, Int.negSucc 23, Int.ofNat 24, Int.negSucc 15, Int.ofNat 6, Int.negSucc 2,
    Int.negSucc 9, Int.ofNat 5, Int.negSucc 8, Int.ofNat 8, Int.ofNat 1, Int.ofNat 5, Int.negSucc 2, Int.negSucc 3,
    Int.negSucc 2, Int.negSucc 7, Int.ofNat 16, Int.ofNat 2, Int.negSucc 16, Int.ofNat 4, Int.ofNat 7, Int.negSucc 4,
    Int.negSucc 1, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 2, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 2, Int.negSucc 1, Int.ofNat 3, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 2, Int.negSucc 2,
    Int.negSucc 1, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 2,
    Int.negSucc 3, Int.ofNat 3, Int.negSucc 4, Int.ofNat 3, Int.negSucc 3, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def cd_HH_l3b_c5_snd_M : List (List Int) := cd_HH_l3b_c5_snd_p0 ++ cd_HH_l3b_c5_snd_p1 ++ cd_HH_l3b_c5_snd_p2 ++ cd_HH_l3b_c5_snd_p3 ++ cd_HH_l3b_c5_snd_p4 ++ cd_HH_l3b_c5_snd_p5 ++ cd_HH_l3b_c5_snd_p6
def cd_HH_l3b_c5_snd : List (List Int) × Nat := (cd_HH_l3b_c5_snd_M, 2897408870)

def cd_HH_l3b_c5 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_HH_l3b_c5_fst, cd_HH_l3b_c5_snd)
theorem cert_cd_HH_l3b_c5 :
    bTube2DPairEq (fBuildCdChunk false false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      cd_HH_l3b_c5 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

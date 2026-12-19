import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_Cd_l2a5

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_LL_l2a_c6_fst_p0 : List (List Int) := [
  [
    Int.ofNat 1749917374833, Int.ofNat 842640377398, Int.negSucc 5181431156300, Int.ofNat 543681725539, Int.ofNat 5472689625521, Int.negSucc 3659264167108, Int.negSucc 1742013127710, Int.ofNat 3085126423656,
    Int.negSucc 858035509421, Int.negSucc 740119998176, Int.ofNat 649092462882, Int.negSucc 134390655885, Int.negSucc 69233976691, Int.ofNat 57872850574, Int.negSucc 20375324838, Int.ofNat 4402487310,
    Int.negSucc 608703597, Int.ofNat 50992991, Int.negSucc 1676442, Int.negSucc 130526, Int.negSucc 683629, Int.negSucc 1094897, Int.negSucc 612276, Int.ofNat 64859,
    Int.ofNat 961092, Int.ofNat 1384300, Int.negSucc 275062, Int.negSucc 1503200, Int.negSucc 78113, Int.ofNat 1000926, Int.ofNat 123429, Int.negSucc 466776,
    Int.negSucc 343733, Int.negSucc 315743, Int.ofNat 642223, Int.ofNat 1586616, Int.negSucc 210445, Int.negSucc 3049679, Int.negSucc 2254221, Int.ofNat 2964874,
    Int.ofNat 6838430, Int.ofNat 1940138, Int.negSucc 9955483, Int.negSucc 2054356, Int.negSucc 93584362, Int.ofNat 532896513, Int.negSucc 1816213757, Int.ofNat 4023097896,
    Int.negSucc 3224525292, Int.negSucc 9411837403, Int.ofNat 36564034677, Int.negSucc 62787808273, Int.ofNat 66105269264, Int.negSucc 44205117256, Int.ofNat 16581319023, Int.negSucc 357920554
],
  [
    Int.ofNat 3843581337015, Int.ofNat 2483484600854, Int.negSucc 11945658978413, Int.ofNat 51074809016, Int.ofNat 13482289378706, Int.negSucc 7650376484345, Int.negSucc 5228857049090, Int.ofNat 7269691162637,
    Int.negSucc 1396959505634, Int.negSucc 2105904096737, Int.ofNat 1519272074679, Int.negSucc 212051899543, Int.negSucc 221308439710, Int.ofNat 153354169038, Int.negSucc 50929320783, Int.ofNat 10610989239,
    Int.negSucc 1425822581, Int.ofNat 117396133, Int.negSucc 2498611, Int.ofNat 585656, Int.negSucc 1680073, Int.negSucc 3003471, Int.negSucc 1440307, Int.ofNat 356427,
    Int.ofNat 3022319, Int.ofNat 3176417, Int.negSucc 2734327, Int.negSucc 3886054, Int.ofNat 2002558, Int.ofNat 2522301, Int.negSucc 1326225, Int.negSucc 870805,
    Int.ofNat 914003, Int.negSucc 532016, Int.negSucc 1161929, Int.ofNat 1863665, Int.ofNat 2792911, Int.negSucc 2649461, Int.negSucc 6679381, Int.ofNat 572632,
    Int.ofNat 11850091, Int.ofNat 8058756, Int.negSucc 12578956, Int.negSucc 7418927, Int.negSucc 134479220, Int.ofNat 689021233, Int.negSucc 2163058279, Int.ofNat 4065219298,
    Int.negSucc 276379, Int.negSucc 21490432871, Int.ofNat 59779809182, Int.negSucc 89234439756, Int.ofNat 81320096138, Int.negSucc 39501212762, Int.negSucc 5188095702, Int.ofNat 29819146797
],
  [
    Int.ofNat 4338644691073, Int.ofNat 3419046223277, Int.negSucc 14034129607035, Int.negSucc 1054741624977, Int.ofNat 16641663724035, Int.negSucc 8259372032299, Int.negSucc 7267456012832, Int.ofNat 8686489112774,
    Int.negSucc 1102446569811, Int.negSucc 2844584482073, Int.ofNat 1806106644052, Int.negSucc 158507445129, Int.negSucc 317183355065, Int.ofNat 198640344562, Int.negSucc 63499202484, Int.ofNat 12893579135,
    Int.negSucc 1696124253, Int.ofNat 137516003, Int.negSucc 1821721, Int.ofNat 1512740, Int.negSucc 1839423, Int.negSucc 3703239, Int.negSucc 1675116, Int.ofNat 472153,
    Int.ofNat 3960070, Int.ofNat 3564728, Int.negSucc 4680038, Int.negSucc 4667754, Int.ofNat 3969837, Int.ofNat 2951212, Int.negSucc 2827551, Int.negSucc 799563,
    Int.ofNat 2479856, Int.negSucc 305726, Int.negSucc 3378606, Int.ofNat 383832, Int.ofNat 5327500, Int.ofNat 521532, Int.negSucc 7825498, Int.negSucc 3182047,
    Int.ofNat 9915763, Int.ofNat 9372468, Int.negSucc 8701513, Int.negSucc 4553027, Int.negSucc 130908432, Int.ofNat 662657238, Int.negSucc 2131821187, Int.ofNat 4138941476,
    Int.negSucc 616046417, Int.negSucc 19723593735, Int.ofNat 57195644347, Int.negSucc 87843776341, Int.ofNat 83543424417, Int.negSucc 46131533147, Int.ofNat 4683894479, Int.ofNat 18503484732
],
  [
    Int.ofNat 4570960606049, Int.ofNat 3629227665565, Int.negSucc 14809795653509, Int.negSucc 1160218370018, Int.ofNat 17595411540932, Int.negSucc 8685031843066, Int.negSucc 7716739123827, Int.ofNat 9172782285192,
    Int.negSucc 1140579176701, Int.negSucc 3017493354830, Int.ofNat 1906834741151, Int.negSucc 163435382929, Int.negSucc 337133551926, Int.ofNat 210401129985, Int.negSucc 67163988792, Int.ofNat 13624184974,
    Int.negSucc 1790948609, Int.ofNat 144944023, Int.negSucc 1904812, Int.ofNat 1736214, Int.negSucc 1684049, Int.negSucc 3742859, Int.negSucc 1825198, Int.ofNat 310850,
    Int.ofNat 3902812, Int.ofNat 3762612, Int.negSucc 4539375, Int.negSucc 4837052, Int.ofNat 3870883, Int.ofNat 3047211, Int.negSucc 2829233, Int.negSucc 845024,
    Int.ofNat 2586017, Int.negSucc 198365, Int.negSucc 3523361, Int.ofNat 125062, Int.ofNat 5346755, Int.ofNat 816237, Int.negSucc 7547329, Int.negSucc 3049362,
    Int.ofNat 9659642, Int.ofNat 8480333, Int.negSucc 9849478, Int.negSucc 704111, Int.negSucc 162278682, Int.ofNat 876261035, Int.negSucc 3017600464, Int.ofNat 6656586405,
    Int.negSucc 5097749164, Int.negSucc 16484284700, Int.ofNat 62627753680, Int.negSucc 107520044642, Int.ofNat 114242390827, Int.negSucc 78701846534, Int.ofNat 33329394667, Int.negSucc 6648738824
],
  [
    Int.ofNat 4324674692992, Int.ofNat 2857576725129, Int.negSucc 13497316833761, Int.negSucc 56860828642, Int.ofNat 15315993451193, Int.negSucc 8569200736662, Int.negSucc 6023650175768, Int.ofNat 8228968912073,
    Int.negSucc 1523030936053, Int.negSucc 2417538238737, Int.ofNat 1718801210045, Int.negSucc 230283172070, Int.negSucc 255931867962, Int.ofNat 175172972654, Int.negSucc 57921620332, Int.ofNat 12032906410,
    Int.negSucc 1613697246, Int.ofNat 132203075, Int.negSucc 2766221, Int.ofNat 1046289, Int.negSucc 1206101, Int.negSucc 2965740, Int.negSucc 1799894, Int.negSucc 109974,
    Int.ofNat 2677098, Int.ofNat 3621531, Int.negSucc 2004738, Int.negSucc 4185930, Int.ofNat 1393922, Int.ofNat 2695373, Int.negSucc 1072457, Int.negSucc 997478,
    Int.ofNat 949624, Int.negSucc 275754, Int.negSucc 1232855, Int.ofNat 1362872, Int.ofNat 2506019, Int.negSucc 2224011, Int.negSucc 5760370, Int.ofNat 1256159,
    Int.ofNat 11228306, Int.ofNat 5676064, Int.negSucc 15608037, Int.ofNat 2099691, Int.negSucc 212977553, Int.ofNat 1225200701, Int.negSucc 4389798690, Int.ofNat 10413693185,
    Int.negSucc 11389291766, Int.negSucc 12937090153, Int.ofNat 72570441638, Int.negSucc 137456879764, Int.ofNat 157211898864, Int.negSucc 120367084054, Int.ofNat 66152290192, Int.negSucc 32963251544
],
  [
    Int.ofNat 3949681333944, Int.ofNat 2061500184718, Int.negSucc 11837266584095, Int.ofNat 938668805891, Int.ofNat 12720777816705, Int.negSucc 8161228709301, Int.negSucc 4285651466767, Int.ofNat 7087468973451,
    Int.negSucc 1813407903140, Int.negSucc 1791639720966, Int.ofNat 1488564463533, Int.negSucc 282304977389, Int.negSucc 173749639198, Int.ofNat 137245921975, Int.negSucc 47547253287, Int.ofNat 10173705572,
    Int.negSucc 1396894668, Int.ofNat 116093685, Int.negSucc 3401314, Int.ofNat 408767, Int.negSucc 754477, Int.negSucc 2211000, Int.negSucc 1739210, Int.negSucc 480157,
    Int.ofNat 1525541, Int.ofNat 3416453, Int.ofNat 291449, Int.negSucc 3523486, Int.negSucc 836503, Int.ofNat 2336400, Int.ofNat 519247, Int.negSucc 1112148,
    Int.negSucc 520217, Int.negSucc 356562, Int.ofNat 760867, Int.ofNat 2432345, Int.ofNat 100147, Int.negSucc 4723677, Int.negSucc 4244346, Int.ofNat 4565731,
    Int.ofNat 12231427, Int.ofNat 3746386, Int.negSucc 19305938, Int.ofNat 3246503, Int.negSucc 240960131, Int.ofNat 1421488053, Int.negSucc 5165636749, Int.ofNat 12573152973,
    Int.negSucc 15177544658, Int.negSucc 10133592299, Int.ofNat 76453600515, Int.negSucc 151791921996, Int.ofNat 178688951417, Int.negSucc 141516582647, Int.ofNat 82910688972, Int.negSucc 46466044397
],
  [
    Int.ofNat 3973788742458, Int.ofNat 2240705364947, Int.negSucc 12058285464413, Int.ofNat 643327424119, Int.ofNat 13183371497669, Int.negSucc 8109044697932, Int.negSucc 4681210836877, Int.ofNat 7260598964585,
    Int.negSucc 1695994638258, Int.negSucc 1929060068317, Int.ofNat 1522277065301, Int.negSucc 262123301193, Int.negSucc 193049221431, Int.ofNat 144995089227, Int.negSucc 49464215691, Int.ofNat 10483554603,
    Int.negSucc 1428995403, Int.ofNat 118106922, Int.negSucc 3097677, Int.ofNat 773500, Int.negSucc 562383, Int.negSucc 2251423, Int.negSucc 1863248, Int.negSucc 622346,
    Int.ofNat 1512946, Int.ofNat 3533353, Int.ofNat 161327, Int.negSucc 3674970, Int.negSucc 627241, Int.ofNat 2420531, Int.ofNat 292997, Int.negSucc 1102745,
    Int.negSucc 140970, Int.negSucc 220618, Int.ofNat 106486, Int.ofNat 1808139, Int.ofNat 823911, Int.negSucc 3403348, Int.negSucc 4281210, Int.ofNat 2988727,
    Int.ofNat 10787912, Int.ofNat 4103912, Int.negSucc 16991047, Int.ofNat 5306926, Int.negSucc 240007758, Int.ofNat 1420258339, Int.negSucc 5232938503, Int.ofNat 12961018467,
    Int.negSucc 16561612503, Int.negSucc 6954501756, Int.ofNat 71920360037, Int.negSucc 148338230464, Int.ofNat 179065823975, Int.negSucc 146490522702, Int.ofNat 91216375523, Int.negSucc 56324736862
],
  [
    Int.ofNat 4409261316590, Int.ofNat 3154761294613, Int.negSucc 13976698866723, Int.negSucc 494023708609, Int.ofNat 16172920861275, Int.negSucc 8588918228017, Int.negSucc 6676420749356, Int.ofNat 8577839138208,
    Int.negSucc 1366653021838, Int.negSucc 2647989300674, Int.ofNat 1788043875108, Int.negSucc 203041162160, Int.negSucc 287358549918, Int.ofNat 188609770651, Int.negSucc 61410657075, Int.ofNat 12626772446,
    Int.negSucc 1679780369, Int.ofNat 136425887, Int.negSucc 2326333, Int.ofNat 1874734, Int.negSucc 419237, Int.negSucc 2778051, Int.negSucc 2187309, Int.negSucc 734759,
    Int.ofNat 2131151, Int.ofNat 3957410, Int.negSucc 1308150, Int.negSucc 4399395, Int.ofNat 957802, Int.ofNat 2812288, Int.negSucc 1012381, Int.negSucc 1045267,
    Int.ofNat 1396483, Int.ofNat 125918, Int.negSucc 2163502, Int.ofNat 7818, Int.ofNat 3296521, Int.ofNat 282968, Int.negSucc 4912433, Int.negSucc 1093098,
    Int.ofNat 7780930, Int.ofNat 4783535, Int.negSucc 12486159, Int.ofNat 11223660, Int.negSucc 249401359, Int.ofNat 1491529943, Int.negSucc 5660434610, Int.ofNat 14500442861,
    Int.negSucc 20375933012, Int.negSucc 1003461255, Int.ofNat 67804541654, Int.negSucc 152506406963, Int.ofNat 194729750148, Int.negSucc 170997715564, Int.ofNat 119827908028, Int.negSucc 86044900856
]
]

private def cd_LL_l2a_c6_fst_p1 : List (List Int) := [
  [
    Int.ofNat 4612106441948, Int.ofNat 3538571340334, Int.negSucc 14832810010147, Int.negSucc 948036061949, Int.ofNat 17468498780058, Int.negSucc 8838035727805, Int.negSucc 7512816329759, Int.ofNat 9158666377726,
    Int.negSucc 1245546573143, Int.negSucc 2951030440137, Int.ofNat 1905627948852, Int.negSucc 181027272578, Int.negSucc 326698623643, Int.ofNat 207186151514, Int.negSucc 66565919309, Int.ofNat 13562478428,
    Int.negSucc 1791006738, Int.ofNat 144369995, Int.negSucc 2069456, Int.ofNat 2517327, Int.ofNat 65805, Int.negSucc 2725788, Int.negSucc 2444433, Int.negSucc 1114808,
    Int.ofNat 1897104, Int.ofNat 4189057, Int.negSucc 1115644, Int.negSucc 4585847, Int.ofNat 936072, Int.ofNat 2893918, Int.negSucc 1183782, Int.negSucc 1054199,
    Int.ofNat 1873359, Int.ofNat 448946, Int.negSucc 2905035, Int.negSucc 1061003, Int.ofNat 3772212, Int.ofNat 2013290, Int.negSucc 4084617, Int.negSucc 2124838,
    Int.ofNat 5524839, Int.ofNat 2976530, Int.negSucc 11989302, Int.ofNat 19943572, Int.negSucc 294639403, Int.ofNat 1817919415, Int.negSucc 7109628677, Int.ofNat 18888624001,
    Int.negSucc 29121658958, Int.ofNat 8150116576, Int.ofNat 70470471595, Int.negSucc 178987227551, Int.ofNat 243688514209, Int.negSucc 229130345044, Int.ofNat 176288197400, Int.negSucc 139046871574
],
  [
    Int.ofNat 3974773254126, Int.ofNat 2616240606184, Int.negSucc 12396040662965, Int.negSucc 34171670627, Int.ofNat 14053052488727, Int.negSucc 7881436348582, Int.negSucc 5513886977553, Int.ofNat 7554770405491,
    Int.negSucc 1407239066270, Int.negSucc 2214254072436, Int.ofNat 1578109923756, Int.negSucc 212897987794, Int.negSucc 234143893799, Int.ofNat 160586129664, Int.negSucc 53137717487, Int.ofNat 11043245795,
    Int.negSucc 1483201559, Int.ofNat 120406207, Int.negSucc 2506989, Int.ofNat 2019638, Int.ofNat 937228, Int.negSucc 1574566, Int.negSucc 2352649, Int.negSucc 1729413,
    Int.ofNat 221985, Int.ofNat 3765301, Int.ofNat 1811437, Int.negSucc 3553995, Int.negSucc 1777469, Int.ofNat 2281039, Int.ofNat 656525, Int.negSucc 1106738,
    Int.ofNat 328844, Int.ofNat 560064, Int.negSucc 805136, Int.negSucc 480706, Int.ofNat 854297, Int.ofNat 42755, Int.negSucc 1236496, Int.ofNat 1535508,
    Int.ofNat 4728443, Int.negSucc 1299859, Int.negSucc 15715773, Int.ofNat 26754924, Int.negSucc 343809459, Int.ofNat 2189992609, Int.negSucc 8702910615, Int.ofNat 23641042622,
    Int.negSucc 38463200401, Int.ofNat 17742697592, Int.ofNat 73370928296, Int.negSucc 206192017295, Int.ofNat 292710958314, Int.negSucc 285524681585, Int.ofNat 229170151167, Int.negSucc 187500665302
],
  [
    Int.ofNat 2656735969119, Int.ofNat 1061132770837, Int.negSucc 7671368550909, Int.ofNat 1219289327288, Int.ofNat 7803932069962, Int.negSucc 5687905356786, Int.negSucc 2161045679553, Int.ofNat 4512782743476,
    Int.negSucc 1470211689510, Int.negSucc 958007567491, Int.ofNat 952945597629, Int.negSucc 232548824770, Int.negSucc 81283014542, Int.ofNat 78824710203, Int.negSucc 28806318549, Int.ofNat 6357896243,
    Int.negSucc 895497462, Int.ofNat 74282688, Int.negSucc 2764735, Int.ofNat 1037578, Int.ofNat 1789034, Int.negSucc 12052, Int.negSucc 1932673, Int.negSucc 2207490,
    Int.negSucc 1802591, Int.ofNat 2795333, Int.ofNat 5166071, Int.negSucc 1880821, Int.negSucc 4914674, Int.ofNat 1286162, Int.ofNat 2896738, Int.negSucc 1054925,
    Int.negSucc 1712584, Int.ofNat 536822, Int.ofNat 1958541, Int.ofNat 545577, Int.negSucc 2729762, Int.negSucc 2629052, Int.ofNat 1949657, Int.ofNat 5550377,
    Int.ofNat 3648790, Int.negSucc 5160078, Int.negSucc 17513926, Int.ofNat 28644002, Int.negSucc 342600868, Int.ofNat 2235758714, Int.negSucc 8985618287, Int.ofNat 24808941715,
    Int.negSucc 41933065746, Int.ofNat 24654817363, Int.ofNat 64693866470, Int.negSucc 200701141764, Int.ofNat 294717271431, Int.negSucc 295077823519, Int.ofNat 243363581111, Int.negSucc 203565117501
],
  [
    Int.ofNat 1401852261445, Int.ofNat 170673790839, Int.negSucc 3700122080065, Int.ofNat 1346495032819, Int.ofNat 3218012337162, Int.negSucc 3238758574532, Int.negSucc 277263564696, Int.ofNat 2077057057506,
    Int.negSucc 1075437468861, Int.negSucc 209973928789, Int.ofNat 445099472664, Int.negSucc 173758669562, Int.negSucc 319311482, Int.ofNat 25454527585, Int.negSucc 11401278386, Int.ofNat 2775101602,
    Int.negSucc 418695824, Int.ofNat 35410256, Int.negSucc 2015336, Int.ofNat 734892, Int.ofNat 2235089, Int.ofNat 898164, Int.negSucc 1473822, Int.negSucc 2275785,
    Int.negSucc 2720996, Int.ofNat 1823689, Int.ofNat 6067474, Int.negSucc 693740, Int.negSucc 5622232, Int.ofNat 535868, Int.ofNat 3409626, Int.negSucc 807891,
    Int.negSucc 2125960, Int.ofNat 615743, Int.ofNat 2426104, Int.ofNat 218243, Int.negSucc 3515219, Int.negSucc 2043102, Int.ofNat 3593769, Int.ofNat 5057701,
    Int.ofNat 382727, Int.negSucc 6422326, Int.negSucc 12665003, Int.ofNat 27838308, Int.negSucc 281560561, Int.ofNat 1880465444, Int.negSucc 7716504048, Int.ofNat 21816507383,
    Int.negSucc 38767196041, Int.ofNat 28891469855, Int.ofNat 42526842663, Int.negSucc 159068122459, Int.ofNat 247084348759, Int.negSucc 258316901215, Int.ofNat 222721517053, Int.negSucc 192869255302
],
  [
    Int.ofNat 615609045267, Int.ofNat 248605266256, Int.negSucc 1779816111587, Int.ofNat 277393511266, Int.ofNat 1814174391357, Int.negSucc 1315604831226, Int.negSucc 506795639560, Int.ofNat 1047195072253,
    Int.negSucc 338151762980, Int.negSucc 224038393628, Int.ofNat 221058019517, Int.negSucc 53428048747, Int.negSucc 19164789283, Int.ofNat 18384890524, Int.negSucc 6702937789, Int.ofNat 1476282989,
    Int.negSucc 209290324, Int.ofNat 16323078, Int.negSucc 521835, Int.ofNat 1310388, Int.ofNat 2357907, Int.ofNat 1026348, Int.negSucc 1162056, Int.negSucc 2074517,
    Int.negSucc 2496255, Int.ofNat 1144897, Int.ofNat 4605318, Int.negSucc 267550, Int.negSucc 3981844, Int.ofNat 191328, Int.ofNat 2186751, Int.negSucc 443331,
    Int.negSucc 836098, Int.ofNat 884035, Int.ofNat 558447, Int.negSucc 1576793, Int.negSucc 1622889, Int.ofNat 1716995, Int.ofNat 3913618, Int.ofNat 785774,
    Int.negSucc 4639389, Int.negSucc 6276254, Int.negSucc 3857072, Int.ofNat 28707022, Int.negSucc 206577878, Int.ofNat 1430050536, Int.negSucc 6122017092, Int.ofNat 18028571853,
    Int.negSucc 34524417544, Int.ofNat 33125153182, Int.ofNat 17445068840, Int.negSucc 111608441925, Int.ofNat 193589190539, Int.negSucc 218929004102, Int.ofNat 203323726846, Int.negSucc 185577870977
],
  [
    Int.negSucc 178107679060, Int.ofNat 205416721652, Int.ofNat 267553215921, Int.negSucc 581699142587, Int.ofNat 115467362013, Int.ofNat 551251286578, Int.negSucc 468376040676, Int.negSucc 87426436009,
    Int.ofNat 312184727988, Int.negSucc 145741494803, Int.negSucc 23119950253, Int.ofNat 52025996613, Int.negSucc 24850411750, Int.ofNat 6193523913, Int.negSucc 770259043, Int.negSucc 16163575,
    Int.ofNat 19202074, Int.negSucc 4018508, Int.ofNat 726497, Int.ofNat 1707360, Int.ofNat 2530871, Int.ofNat 1307276, Int.negSucc 809444, Int.negSucc 1915142,
    Int.negSucc 2478197, Int.ofNat 396163, Int.ofNat 3579488, Int.ofNat 328262, Int.negSucc 2779159, Int.negSucc 258055, Int.ofNat 1279705, Int.negSucc 95554,
    Int.ofNat 117387, Int.ofNat 1138678, Int.negSucc 748769, Int.negSucc 3077905, Int.negSucc 516214, Int.ofNat 4614386, Int.ofNat 4785919, Int.negSucc 1997587,
    Int.negSucc 9086727, Int.negSucc 7443360, Int.ofNat 2557769, Int.ofNat 31089558, Int.negSucc 151944025, Int.ofNat 1122360290, Int.negSucc 5085521192, Int.ofNat 15745065618,
    Int.negSucc 32674504191, Int.ofNat 38164400053, Int.negSucc 2083063782, Int.negSucc 78738052279, Int.ofNat 160382083638, Int.negSucc 199074786984, Int.ofNat 199358456007, Int.negSucc 190668343510
],
  [
    Int.negSucc 1665813929492, Int.negSucc 1020598642068, Int.ofNat 5127660339074, Int.negSucc 123085336517, Int.negSucc 5714721893312, Int.ofNat 3350392326744, Int.ofNat 2142499744403, Int.negSucc 3107661434537,
    Int.ofNat 648768992032, Int.ofNat 870361557333, Int.negSucc 650318869920, Int.ofNat 99305419239, Int.ofNat 89788406579, Int.negSucc 64145681964, Int.ofNat 21527317003, Int.negSucc 4516932378,
    Int.ofNat 608576605, Int.negSucc 51486466, Int.ofNat 1206730, Int.ofNat 906414, Int.ofNat 2829174, Int.ofNat 2464393, Int.negSucc 81035, Int.negSucc 1808848,
    Int.negSucc 3554059, Int.negSucc 956710, Int.ofNat 4764411, Int.ofNat 1985949, Int.negSucc 3824446, Int.negSucc 1306428, Int.ofNat 2118670, Int.ofNat 209299,
    Int.negSucc 812173, Int.ofNat 1100923, Int.ofNat 667443, Int.negSucc 2760393, Int.negSucc 2564019, Int.ofNat 3579405, Int.ofNat 7135914, Int.negSucc 31640,
    Int.negSucc 11200887, Int.negSucc 10469368, Int.ofNat 4217517, Int.ofNat 29524115, Int.negSucc 95014695, Int.ofNat 807476039, Int.negSucc 3926455774, Int.ofNat 12921165455,
    Int.negSucc 29273536034, Int.ofNat 40391810942, Int.negSucc 19069356098, Int.negSucc 44879991218, Int.ofNat 120264715390, Int.negSucc 166840320683, Int.ofNat 179768084480, Int.negSucc 178904706892
],
  [
    Int.negSucc 3796221373902, Int.negSucc 3047031127161, Int.ofNat 12329177634915, Int.ofNat 1022914575355, Int.negSucc 14689408111816, Int.ofNat 7193249849548, Int.ofNat 6481750572323, Int.negSucc 7644041252644,
    Int.ofNat 922111774066, Int.ofNat 2531036055258, Int.negSucc 1588584737463, Int.ofNat 131458414759, Int.ofNat 283578861057, Int.negSucc 176101566666, Int.ofNat 56100837956, Int.negSucc 11364658057,
    Int.ofNat 1491026619, Int.negSucc 121351425, Int.ofNat 1535290, Int.negSucc 789206, Int.ofNat 2768525, Int.ofNat 3918796, Int.ofNat 1071061, Int.negSucc 1345492,
    Int.negSucc 4781591, Int.negSucc 2866698, Int.ofNat 6301197, Int.ofNat 4270871, Int.negSucc 5350536, Int.negSucc 2700191, Int.ofNat 3515070, Int.ofNat 576149,
    Int.negSucc 2594774, Int.ofNat 705961, Int.ofNat 3305088, Int.negSucc 1183656, Int.negSucc 5651934, Int.ofNat 454723, Int.ofNat 9168034, Int.ofNat 3288692,
    Int.negSucc 11580281, Int.negSucc 11900195, Int.ofNat 6427928, Int.ofNat 17754240, Int.ofNat 28982888, Int.ofNat 32084421, Int.negSucc 804754722, Int.ofNat 4389369481,
    Int.negSucc 15287807362, Int.ofNat 33726031789, Int.negSucc 45518859613, Int.ofNat 30678754532, Int.ofNat 11467179970, Int.negSucc 58579275717, Int.ofNat 90471266184, Int.negSucc 104089328384
]
]

private def cd_LL_l2a_c6_fst_p2 : List (List Int) := [
  [
    Int.negSucc 5273278432095, Int.negSucc 4165419258627, Int.ofNat 17066144169391, Int.ofNat 1299769909576, Int.negSucc 20249378625725, Int.ofNat 10032556002317, Int.ofNat 8854889322296, Int.negSucc 10565431852160,
    Int.ofNat 1332334161214, Int.ofNat 3464856242338, Int.negSucc 2196642079987, Int.ofNat 191360254068, Int.ofNat 386588772272, Int.negSucc 241840136462, Int.ofNat 77274415418, Int.negSucc 15685596155,
    Int.ofNat 2063161724, Int.negSucc 166998836, Int.ofNat 2236617, Int.negSucc 2006862, Int.ofNat 1871951, Int.ofNat 4260773, Int.ofNat 2124011, Int.negSucc 300039,
    Int.negSucc 4400636, Int.negSucc 4349073, Int.ofNat 5049520, Int.ofNat 5550222, Int.negSucc 4295762, Int.negSucc 3497464, Int.ofNat 3158352, Int.ofNat 985776,
    Int.negSucc 2909845, Int.ofNat 208208, Int.ofNat 3966531, Int.negSucc 143663, Int.negSucc 6009672, Int.negSucc 869513, Int.ofNat 8516046, Int.ofNat 3298372,
    Int.negSucc 11073495, Int.negSucc 9436926, Int.ofNat 11732601, Int.negSucc 90727, Int.ofNat 194433253, Int.negSucc 1061837737, Int.ofNat 3694807959, Int.negSucc 8297457293,
    Int.ofNat 7026357406, Int.ofNat 18040216578, Int.negSucc 73190335816, Int.ofNat 128320656851, Int.negSucc 138808135866, Int.ofNat 98446596244, Int.negSucc 45334208562, Int.ofNat 13809448869
],
  [
    Int.negSucc 5359147081070, Int.negSucc 3556147363889, Int.ofNat 16739238853307, Int.ofNat 97757471543, Int.negSucc 19014240999796, Int.ofNat 10609474397236, Int.ofNat 7497949761637, Int.negSucc 10208905331973,
    Int.ofNat 1875583472654, Int.ofNat 3007259028843, Int.negSucc 2132124772037, Int.ofNat 283358418367, Int.ofNat 318808561346, Int.negSucc 217701340440, Int.ofNat 71924042488, Int.negSucc 14932944357,
    Int.ofNat 2002762335, Int.negSucc 163255865, Int.ofNat 3431662, Int.negSucc 1947044, Int.ofNat 204746, Int.ofNat 2907603, Int.ofNat 2624963, Int.ofNat 1141710,
    Int.negSucc 1894035, Int.negSucc 4684687, Int.ofNat 212465, Int.ofNat 4914853, Int.ofNat 163448, Int.negSucc 3147825, Int.ofNat 325665, Int.ofNat 1328559,
    Int.negSucc 839805, Int.negSucc 198030, Int.ofNat 1238925, Int.negSucc 559464, Int.negSucc 1950109, Int.ofNat 1576303, Int.ofNat 4234530, Int.negSucc 2396084,
    Int.negSucc 10373689, Int.negSucc 1913737, Int.ofNat 21312166, Int.negSucc 19833427, Int.ofNat 368500042, Int.negSucc 2273419715, Int.ofNat 8728030199, Int.negSucc 22743948138,
    Int.ofNat 33423021983, Int.negSucc 3538928757, Int.negSucc 97200089253, Int.ofNat 229916253432, Int.negSucc 302073182839, Int.ofNat 273799661383, Int.negSucc 200587884823, Int.ofNat 150739808697
],
  [
    Int.negSucc 3374705734991, Int.negSucc 1525795400038, Int.ofNat 9903452099513, Int.negSucc 1227478344468, Int.negSucc 10324078388465, Int.ofNat 7116483865855, Int.ofNat 3139408332947, Int.negSucc 5871262921010,
    Int.ofNat 1730557857116, Int.ofNat 1351940189341, Int.negSucc 1236834176052, Int.ofNat 272052314424, Int.ofNat 122707455513, Int.negSucc 107502333852, Int.ofNat 38327162005, Int.negSucc 8341172631,
    Int.ofNat 1161835639, Int.negSucc 96325073, Int.ofNat 3187963, Int.negSucc 1110201, Int.negSucc 1338124, Int.ofNat 690690, Int.ofNat 2190185, Int.ofNat 2044765,
    Int.ofNat 1062913, Int.negSucc 3417645, Int.negSucc 4389999, Int.ofNat 2699818, Int.ofNat 4316816, Int.negSucc 1824947, Int.negSucc 2526930, Int.ofNat 1220440,
    Int.ofNat 1471427, Int.negSucc 369899, Int.negSucc 1603160, Int.negSucc 993391, Int.ofNat 1870715, Int.ofNat 3070533, Int.negSucc 159698, Int.negSucc 5079789,
    Int.negSucc 6161411, Int.ofNat 2444860, Int.ofNat 18793318, Int.negSucc 24488440, Int.ofNat 348694485, Int.negSucc 2225885768, Int.ofNat 8805761044, Int.negSucc 23874685461,
    Int.ofNat 38804845647, Int.negSucc 18084945532, Int.negSucc 72831896978, Int.ofNat 204674540122, Int.negSucc 289260724703, Int.ofNat 279835318862, Int.negSucc 221892589241, Int.ofNat 179635513644
],
  [
    Int.negSucc 1928342956083, Int.negSucc 474156337570, Int.ofNat 5303670288764, Int.negSucc 1419771204018, Int.negSucc 4980152433071, Int.ofNat 4309241390402, Int.ofNat 912273537322, Int.negSucc 3044431293411,
    Int.ofNat 1295146675635, Int.ofNat 470627612182, Int.negSucc 647836302010, Int.ofNat 207652742494, Int.ofNat 26610686109, Int.negSucc 44937913151, Int.ofNat 18019143314, Int.negSucc 4173848708,
    Int.ofNat 609143430, Int.negSucc 50879111, Int.ofNat 2551289, Int.negSucc 859487, Int.negSucc 2387490, Int.negSucc 848661, Int.ofNat 1689104, Int.ofNat 2497133,
    Int.ofNat 2838902, Int.negSucc 2159128, Int.negSucc 6535732, Int.ofNat 923936, Int.ofNat 6079846, Int.negSucc 667154, Int.negSucc 3650142, Int.ofNat 924274,
    Int.ofNat 2291480, Int.negSucc 720714, Int.negSucc 2810839, Int.negSucc 294989, Int.ofNat 4283697, Int.ofNat 2817616, Int.negSucc 4310537, Int.negSucc 7159407,
    Int.negSucc 1383688, Int.ofNat 8995050, Int.ofNat 18033153, Int.negSucc 34768732, Int.ofNat 357716616, Int.negSucc 2393601106, Int.ofNat 9763273327, Int.negSucc 27413636763,
    Int.ofNat 47951237091, Int.negSucc 33073609513, Int.negSucc 60671858910, Int.ofNat 210176231449, Int.negSucc 320342627426, Int.ofNat 330914959501, Int.negSucc 282171126271, Int.ofNat 242194512858
],
  [
    Int.ofNat 1042136341269, Int.ofNat 725635685595, Int.negSucc 3285891170827, Int.negSucc 80356125271, Int.ofNat 3777188293754, Int.negSucc 2043483301360, Int.negSucc 1533860879843, Int.ofNat 2013072412764,
    Int.negSucc 339180826606, Int.negSucc 610783303064, Int.ofNat 419987242705, Int.negSucc 50811253178, Int.negSucc 65668862729, Int.ofNat 43736958006, Int.negSucc 14316890343, Int.ofNat 2955922892,
    Int.negSucc 392526023, Int.ofNat 32987663, Int.negSucc 969463, Int.negSucc 1072626, Int.negSucc 2477857, Int.negSucc 1688603, Int.ofNat 548586, Int.ofNat 1806540,
    Int.ofNat 2896103, Int.ofNat 13004, Int.negSucc 4325725, Int.negSucc 841312, Int.ofNat 3557240, Int.ofNat 498055, Int.negSucc 1993017, Int.ofNat 75600,
    Int.ofNat 645552, Int.negSucc 836841, Int.ofNat 44091, Int.ofNat 2219685, Int.ofNat 634822, Int.negSucc 3915858, Int.negSucc 3927151, Int.ofNat 3438077,
    Int.ofNat 9048475, Int.ofNat 3159635, Int.negSucc 8630383, Int.negSucc 18466814, Int.ofNat 46883505, Int.negSucc 396389888, Int.ofNat 2130743808, Int.negSucc 7524816293,
    Int.ofNat 18778826093, Int.negSucc 30809568821, Int.ofNat 27246424861, Int.ofNat 3561755055, Int.negSucc 49123255920, Int.ofNat 84877005890, Int.negSucc 101867908694, Int.ofNat 107082153983
],
  [
    Int.ofNat 689175241421, Int.ofNat 194270951464, Int.negSucc 1917813369623, Int.ofNat 462965038173, Int.ofNat 1837102000105, Int.negSucc 1525396526573, Int.negSucc 380522472964, Int.ofNat 1107360163500,
    Int.negSucc 443998951128, Int.negSucc 186858966086, Int.ofNat 235169896405, Int.negSucc 70975427121, Int.negSucc 12212804688, Int.ofNat 17083995681, Int.negSucc 6680772096, Int.ofNat 1530291181,
    Int.negSucc 218433593, Int.ofNat 20593262, Int.negSucc 524700, Int.negSucc 1262947, Int.negSucc 2832562, Int.negSucc 2163475, Int.ofNat 314980, Int.ofNat 1917664,
    Int.ofNat 3266087, Int.ofNat 544790, Int.negSucc 4460569, Int.negSucc 1568075, Int.ofNat 3536098, Int.ofNat 1117314, Int.negSucc 1783075, Int.negSucc 136217,
    Int.ofNat 501869, Int.negSucc 1330976, Int.negSucc 725733, Int.ofNat 3054192, Int.ofNat 3412590, Int.negSucc 2874382, Int.negSucc 8376086, Int.negSucc 3476325,
    Int.ofNat 9809835, Int.ofNat 15971576, Int.ofNat 5493043, Int.negSucc 42918186, Int.ofNat 226784205, Int.negSucc 1710350547, Int.ofNat 7534670574, Int.negSucc 22786142179,
    Int.ofNat 45356018888, Int.negSucc 47019390511, Int.negSucc 15279933958, Int.ofNat 139583772387, Int.negSucc 255793284123, Int.ofNat 301791547898, Int.negSucc 291180268103, Int.ofNat 271886578270
],
  [
    Int.ofNat 5978706328506, Int.ofNat 3640053561096, Int.negSucc 18382548039606, Int.ofNat 482348450608, Int.ofNat 20457347433244, Int.negSucc 12037373833375, Int.negSucc 7639676857380, Int.ofNat 11135321622234,
    Int.negSucc 2345381130994, Int.negSucc 3106677309879, Int.ofNat 2330581291118, Int.negSucc 359312258836, Int.negSucc 319793681643, Int.ofNat 229286746466, Int.negSucc 77042479201, Int.ofNat 16173593356,
    Int.negSucc 2187103890, Int.ofNat 179875379, Int.negSucc 4914328, Int.ofNat 457445, Int.negSucc 1940811, Int.negSucc 3566605, Int.negSucc 1932645, Int.ofNat 171874,
    Int.ofNat 3373235, Int.ofNat 4226300, Int.negSucc 2144656, Int.negSucc 4748549, Int.ofNat 1191233, Int.ofNat 3006259, Int.negSucc 854942, Int.negSucc 1251200,
    Int.ofNat 216151, Int.negSucc 461959, Int.ofNat 775376, Int.ofNat 3168010, Int.negSucc 507021, Int.negSucc 7547822, Int.negSucc 4875183, Int.ofNat 10624755,
    Int.ofNat 18896574, Int.negSucc 1320121, Int.negSucc 36598804, Int.ofNat 12037733, Int.negSucc 402763926, Int.ofNat 2478164448, Int.negSucc 9105522268, Int.ofNat 22464826577,
    Int.negSucc 27972176674, Int.negSucc 16488178035, Int.ofNat 137462136372, Int.negSucc 280137218059, Int.ofNat 339690440119, Int.negSucc 282990511717, Int.ofNat 182945600288, Int.negSucc 118384625801
],
  [
    Int.ofNat 2854073883336, Int.ofNat 2510470551136, Int.negSucc 9465040592993, Int.negSucc 1166036437912, Int.ofNat 11549666556529, Int.negSucc 5271955133761, Int.negSucc 5359220629217, Int.ofNat 5915967605850,
    Int.negSucc 522868235160, Int.negSucc 2069277204960, Int.ofNat 1226200893370, Int.negSucc 69653816909, Int.negSucc 237331955800, Int.ofNat 141522255661, Int.negSucc 44324917150, Int.ofNat 8870207681,
    Int.negSucc 1152212823, Int.ofNat 93550327, Int.ofNat 237718, Int.ofNat 2002782, Int.negSucc 1396327, Int.negSucc 3585595, Int.negSucc 1835023, Int.ofNat 219002,
    Int.ofNat 3624197, Int.ofNat 3586325, Int.negSucc 4578736, Int.negSucc 4852044, Int.ofNat 4062796, Int.ofNat 3216712, Int.negSucc 2855320, Int.negSucc 775883,
    Int.ofNat 3051045, Int.negSucc 450739, Int.negSucc 5712098, Int.negSucc 657682, Int.ofNat 9909712, Int.ofNat 5901594, Int.negSucc 11697509, Int.negSucc 16016494,
    Int.ofNat 3962807, Int.ofNat 24145830, Int.ofNat 18485653, Int.negSucc 28543603, Int.ofNat 140369789, Int.negSucc 1218219451, Int.ofNat 5236526557, Int.negSucc 15610153234,
    Int.ofNat 30064940656, Int.negSucc 26789879794, Int.negSucc 24790511504, Int.ofNat 119161247649, Int.negSucc 202032838950, Int.ofNat 229425095501, Int.negSucc 214834563683, Int.ofNat 195996196417
]
]

private def cd_LL_l2a_c6_fst_p3 : List (List Int) := [
  [
    Int.ofNat 8773801701283, Int.ofNat 5815951894247, Int.negSucc 27399731084991, Int.negSucc 149333413199, Int.ofNat 31117093168735, Int.negSucc 17374334265618, Int.negSucc 12263233413256, Int.ofNat 16711106094387,
    Int.negSucc 3076095676389, Int.negSucc 4919267354182, Int.ofNat 3490350205021, Int.negSucc 464977265130, Int.negSucc 521204844690, Int.ofNat 356152349640, Int.negSucc 117690863629, Int.ofNat 24437885383,
    Int.negSucc 3280078074, Int.ofNat 264864834, Int.negSucc 6849272, Int.ofNat 3563340, Int.ofNat 2222907, Int.negSucc 2188320, Int.negSucc 4180045, Int.negSucc 3539303,
    Int.negSucc 395810, Int.ofNat 6578466, Int.ofNat 4772521, Int.negSucc 5619461, Int.negSucc 4596304, Int.ofNat 3378400, Int.ofNat 1839058, Int.negSucc 1971997,
    Int.negSucc 239486, Int.ofNat 1711682, Int.ofNat 1622978, Int.negSucc 812731, Int.negSucc 5340760, Int.negSucc 5354324, Int.ofNat 5735556, Int.ofNat 19861200,
    Int.ofNat 12069597, Int.negSucc 26742948, Int.negSucc 64030303, Int.ofNat 94654072, Int.negSucc 1044029232, Int.ofNat 6941733577, Int.negSucc 27740842136, Int.ofNat 75922872497,
    Int.negSucc 124926974095, Int.ofNat 58921160560, Int.ofNat 239891388012, Int.negSucc 682494379311, Int.ofNat 980900256455, Int.negSucc 973349122499, Int.ofNat 798179398714, Int.negSucc 663488218093
],
  [
    Int.negSucc 3748856437578, Int.negSucc 2503563277586, Int.ofNat 11724626454518, Int.ofNat 96809692276, Int.negSucc 13340895297541, Int.ofNat 7415294614849, Int.ofNat 5281793909457, Int.negSucc 7158130421388,
    Int.ofNat 1301883385100, Int.ofNat 2116358207382, Int.negSucc 1494997550282, Int.ofNat 196734867657, Int.ofNat 224578449389, Int.negSucc 152917308348, Int.ofNat 50462256563, Int.negSucc 10471698883,
    Int.ofNat 1401487124, Int.negSucc 114293937, Int.ofNat 4112926, Int.ofNat 1305033, Int.ofNat 2908064, Int.ofNat 2117531, Int.negSucc 393001, Int.negSucc 1875619,
    Int.negSucc 3439292, Int.negSucc 563388, Int.ofNat 4354538, Int.ofNat 1159141, Int.negSucc 3347105, Int.negSucc 481980, Int.ofNat 2019695, Int.ofNat 103062,
    Int.negSucc 95814, Int.ofNat 483535, Int.negSucc 2915510, Int.negSucc 3320257, Int.ofNat 5418672, Int.ofNat 10940882, Int.negSucc 1407796, Int.negSucc 21256014,
    Int.negSucc 17542751, Int.ofNat 18040314, Int.ofNat 48685094, Int.negSucc 20682173, Int.ofNat 389438005, Int.negSucc 2604572335, Int.ofNat 9676855866, Int.negSucc 24262788054,
    Int.ofNat 31204091349, Int.ofNat 16764710893, Int.negSucc 153012541763, Int.ofNat 320551066677, Int.negSucc 401554508200, Int.ofNat 352604468303, Int.negSucc 248960735786, Int.ofNat 178389968459
],
  [
    Int.ofNat 517605812160, Int.negSucc 1003638553017, Int.negSucc 414046739650, Int.ofNat 2423984721290, Int.negSucc 1273955763709, Int.negSucc 1850003558664, Int.ofNat 2260413696057, Int.negSucc 61640558573,
    Int.negSucc 1220440076181, Int.ofNat 731442616241, Int.ofNat 7496366073, Int.negSucc 204728509609, Int.ofNat 116730700207, Int.negSucc 34854935394, Int.ofNat 6205293916, Int.negSucc 563547084,
    Int.negSucc 8238407, Int.ofNat 176305, Int.negSucc 4628124, Int.negSucc 457711, Int.ofNat 5375524, Int.ofNat 5483610, Int.negSucc 296580, Int.negSucc 4013159,
    Int.negSucc 8262762, Int.negSucc 1190401, Int.ofNat 14247378, Int.ofNat 4530944, Int.negSucc 12845490, Int.negSucc 3128141, Int.ofNat 7833666, Int.negSucc 266060,
    Int.negSucc 6153081, Int.ofNat 2224233, Int.ofNat 10908662, Int.negSucc 134620, Int.negSucc 20189660, Int.negSucc 11541101, Int.ofNat 24449145, Int.ofNat 36604625,
    Int.negSucc 2960653, Int.negSucc 56025182, Int.negSucc 65652183, Int.ofNat 115133844, Int.negSucc 927603104, Int.ofNat 6645992501, Int.negSucc 27435104461, Int.ofNat 78049800016,
    Int.negSucc 139038343783, Int.ofNat 98610018380, Int.ofNat 176391090903, Int.negSucc 626497249796, Int.ofNat 973794641825, Int.negSucc 1031267215668, Int.ofNat 904597520747, Int.negSucc 791199941976
],
  [
    Int.negSucc 12626406027020, Int.negSucc 8413745856786, Int.ofNat 39470751306749, Int.ofNat 294046620066, Int.negSucc 44883544850642, Int.ofNat 24978166352238, Int.ofNat 17745899996637, Int.negSucc 24085006673366,
    Int.ofNat 4393892428589, Int.ofNat 7112880656140, Int.negSucc 5029929012135, Int.ofNat 663625527219, Int.ofNat 754803270300, Int.negSucc 514349180336, Int.ofNat 169795654383, Int.negSucc 35235700551,
    Int.ofNat 4724512881, Int.negSucc 382598729, Int.ofNat 10301915, Int.negSucc 3334508, Int.negSucc 291058, Int.ofNat 4411167, Int.ofNat 4683112, Int.ofNat 2647726,
    Int.negSucc 2399332, Int.negSucc 8281209, Int.negSucc 1788777, Int.ofNat 7807532, Int.ofNat 2360830, Int.negSucc 4619173, Int.negSucc 360962, Int.ofNat 2407860,
    Int.negSucc 171862, Int.negSucc 1446415, Int.negSucc 2893019, Int.negSucc 1371143, Int.ofNat 7841614, Int.ofNat 12371508, Int.negSucc 5082238, Int.negSucc 33192583,
    Int.negSucc 25886055, Int.ofNat 36680876, Int.ofNat 99392256, Int.negSucc 111786531, Int.ofNat 1378863918, Int.negSucc 9121462589, Int.ofNat 35887455775, Int.negSucc 96484144652,
    Int.ofNat 152097457345, Int.negSucc 48368118491, Int.negSucc 360205732718, Int.ofNat 938980444084, Int.negSucc 1303990622258, Int.ofNat 1257455263503, Int.negSucc 998822787605, Int.ofNat 807613408977
],
  [
    Int.negSucc 731390098571, Int.negSucc 210676175904, Int.ofNat 2038358591836, Int.negSucc 482739294142, Int.negSucc 1956678554342, Int.ofNat 1612302321254, Int.ofNat 412295458546, Int.negSucc 1174035667928,
    Int.ofNat 465368255177, Int.ofNat 201085924667, Int.negSucc 248981156635, Int.ofNat 74063917186, Int.ofNat 13651519533, Int.negSucc 18351976775, Int.ofNat 7140662293, Int.negSucc 1628466942,
    Int.ofNat 234472863, Int.negSucc 21823602, Int.negSucc 1322161, Int.negSucc 1666133, Int.negSucc 180346, Int.ofNat 2096264, Int.ofNat 2134586, Int.ofNat 1005313,
    Int.negSucc 980062, Int.negSucc 3536919, Int.negSucc 108681, Int.ofNat 4090206, Int.ofNat 223390, Int.negSucc 3015483, Int.negSucc 155789, Int.ofNat 1044973,
    Int.negSucc 1056421, Int.ofNat 647906, Int.ofNat 4872348, Int.ofNat 149599, Int.negSucc 10830957, Int.negSucc 7861736, Int.ofNat 13162969, Int.ofNat 24811359,
    Int.ofNat 1350352, Int.negSucc 37077658, Int.negSucc 42150522, Int.ofNat 50094973, Int.negSucc 367170818, Int.ofNat 2795969159, Int.negSucc 11349101382, Int.ofNat 31680909781,
    Int.negSucc 53556084277, Int.ofNat 25947657237, Int.ofNat 107167595528, Int.negSucc 311654871041, Int.ofNat 460370447310, Int.negSucc 474689752338, Int.ofNat 407496016157, Int.negSucc 349700264879
],
  [
    Int.negSucc 1326575155488, Int.ofNat 452817441083, Int.ofNat 2953113466269, Int.negSucc 2383723387975, Int.negSucc 1627881087048, Int.ofNat 3441958367895, Int.negSucc 1097767996811, Int.negSucc 1489248276597,
    Int.ofNat 1492154311233, Int.negSucc 266968288025, Int.negSucc 331126417380, Int.ofNat 245498896722, Int.negSucc 67023146265, Int.ofNat 1402078861, Int.ofNat 4790393817, Int.negSucc 1710579543,
    Int.ofNat 313557012, Int.negSucc 24480427, Int.ofNat 4748793, Int.negSucc 883954, Int.negSucc 6830984, Int.negSucc 5571501, Int.ofNat 1460945, Int.ofNat 5460171,
    Int.ofNat 9397599, Int.negSucc 261861, Int.negSucc 16662095, Int.negSucc 3451444, Int.ofNat 14893018, Int.ofNat 2390658, Int.negSucc 8842520, Int.ofNat 712993,
    Int.ofNat 6121835, Int.negSucc 2758402, Int.negSucc 10032789, Int.ofNat 1487223, Int.ofNat 19103792, Int.ofNat 8722758, Int.negSucc 24753493, Int.negSucc 33047817,
    Int.ofNat 6125720, Int.ofNat 54761134, Int.ofNat 62471650, Int.negSucc 128122936, Int.ofNat 1022900261, Int.negSucc 7261698707, Int.ofNat 30132905556, Int.negSucc 86147348097,
    Int.ofNat 155194757229, Int.negSucc 116602529746, Int.negSucc 176544475414, Int.ofNat 664623278480, Int.negSucc 1047748851144, Int.ofNat 1119266865503, Int.negSucc 989502305142, Int.ofNat 870902195612
],
  [
    Int.ofNat 6421962569583, Int.ofNat 4676854126404, Int.negSucc 20430309427938, Int.negSucc 867745643436, Int.ofNat 23746744130701, Int.negSucc 12460999612602, Int.negSucc 9906990204227, Int.ofNat 12559796260461,
    Int.negSucc 1928327765059, Int.negSucc 3919430816661, Int.ofNat 2617039950995, Int.negSucc 285276796417, Int.negSucc 427413046814, Int.ofNat 278092497195, Int.negSucc 90241040332, Int.ofNat 18512723893,
    Int.negSucc 2458693389, Int.ofNat 198102615, Int.negSucc 4409078, Int.ofNat 2264547, Int.negSucc 51627, Int.negSucc 2747459, Int.negSucc 2480726, Int.negSucc 1167970,
    Int.ofNat 1937063, Int.ofNat 4392183, Int.negSucc 623159, Int.negSucc 4493611, Int.ofNat 331093, Int.ofNat 2667321, Int.negSucc 912401, Int.negSucc 1150062,
    Int.ofNat 1224143, Int.ofNat 776674, Int.negSucc 383774, Int.negSucc 277594, Int.negSucc 1414947, Int.negSucc 3464156, Int.ofNat 798887, Int.ofNat 12061655,
    Int.ofNat 11269155, Int.negSucc 14484965, Int.negSucc 42756071, Int.ofNat 51808587, Int.negSucc 632595083, Int.ofNat 4160263860, Int.negSucc 16377758445, Int.ofNat 44010711487,
    Int.negSucc 69270503308, Int.ofNat 21704853766, Int.ofNat 164998221442, Int.negSucc 429277719624, Int.ofNat 595878631096, Int.negSucc 574644310160, Int.ofNat 456692740357, Int.negSucc 369544692973
],
  [
    Int.ofNat 7372910082999, Int.ofNat 3972460190076, Int.negSucc 22207842866145, Int.ofNat 1527786158943, Int.ofNat 24033717464432, Int.negSucc 15159302412168, Int.negSucc 8275865471275, Int.ofNat 13328026971180,
    Int.negSucc 3289754232853, Int.negSucc 3438929111803, Int.ofNat 2797337343215, Int.negSucc 510780539315, Int.negSucc 337901359091, Int.ofNat 261345319170, Int.negSucc 89968680703, Int.ofNat 19176357265,
    Int.negSucc 2625072117, Int.ofNat 217457215, Int.negSucc 6520790, Int.ofNat 607646, Int.negSucc 1495747, Int.negSucc 3918486, Int.negSucc 2937235, Int.negSucc 698523,
    Int.ofNat 2863264, Int.ofNat 5880617, Int.ofNat 211329, Int.negSucc 6053525, Int.negSucc 1220983, Int.ofNat 3950708, Int.ofNat 718626, Int.negSucc 1903657,
    Int.negSucc 927450, Int.negSucc 539819, Int.ofNat 1929287, Int.ofNat 4410128, Int.negSucc 1249362, Int.negSucc 9774270, Int.negSucc 5987240, Int.ofNat 12201716,
    Int.ofNat 23015999, Int.ofNat 1102319, Int.negSucc 42786055, Int.ofNat 14591525, Int.negSucc 512166809, Int.ofNat 3123781496, Int.negSucc 11550061588, Int.ofNat 28780270409,
    Int.negSucc 37245861871, Int.negSucc 14817265998, Int.ofNat 161223814649, Int.negSucc 336367758870, Int.ofNat 411507203275, Int.negSucc 344318351200, Int.ofNat 223429063448, Int.negSucc 145578565398
]
]

private def cd_LL_l2a_c6_fst_p4 : List (List Int) := [
  [
    Int.negSucc 3151759289826, Int.negSucc 2634220594073, Int.ofNat 10330194425370, Int.ofNat 1037696588032, Int.negSucc 12439945905300, Int.ofNat 5911331907763, Int.ofNat 5614383421678, Int.negSucc 6431823745822,
    Int.ofNat 687012805207, Int.ofNat 2181238402545, Int.negSucc 1335434582715, Int.ofNat 95981097144, Int.ofNat 246703883953, Int.negSucc 150509998343, Int.ofNat 47591278891, Int.negSucc 9592365233,
    Int.ofNat 1251374485, Int.negSucc 101275648, Int.ofNat 2742642, Int.ofNat 1453282, Int.ofNat 4339967, Int.ofNat 3054666, Int.negSucc 1024854, Int.negSucc 3209323,
    Int.negSucc 5429263, Int.ofNat 78857, Int.ofNat 8435421, Int.ofNat 1339148, Int.negSucc 7124075, Int.negSucc 567203, Int.ofNat 4356747, Int.negSucc 280798,
    Int.negSucc 1750153, Int.ofNat 903439, Int.negSucc 633865, Int.negSucc 3019392, Int.ofNat 1837798, Int.ofNat 8612837, Int.ofNat 2355009, Int.negSucc 15413337,
    Int.negSucc 17293248, Int.ofNat 10337655, Int.ofNat 37003060, Int.ofNat 685851, Int.ofNat 187890027, Int.negSucc 1220600942, Int.ofNat 3998320237, Int.negSucc 8201079570,
    Int.ofNat 2742682358, Int.ofNat 37238620344, Int.negSucc 118940292744, Int.ofNat 197897501088, Int.negSucc 211922733047, Int.ofNat 154083583548, Int.negSucc 77278330119, Int.ofNat 29578565516
],
  [
    Int.ofNat 677989597702, Int.negSucc 299665139212, Int.negSucc 1448973415950, Int.ofNat 1341730074453, Int.ofNat 676809724961, Int.negSucc 1803412663853, Int.ofNat 710992909023, Int.ofNat 711343812655,
    Int.negSucc 816825215408, Int.ofNat 187701222515, Int.ofNat 160074400119, Int.negSucc 134914187310, Int.ofNat 41861116049, Int.negSucc 3569676013, Int.negSucc 1777841072, Int.ofNat 773661498,
    Int.negSucc 150380291, Int.ofNat 11030674, Int.negSucc 4068962, Int.negSucc 1141533, Int.ofNat 2770820, Int.ofNat 3818954, Int.ofNat 668753, Int.negSucc 1801460,
    Int.negSucc 4914276, Int.negSucc 1942053, Int.ofNat 8096679, Int.ofNat 4122054, Int.negSucc 7359503, Int.negSucc 2966605, Int.ofNat 4493831, Int.ofNat 196502,
    Int.negSucc 4225457, Int.ofNat 1523715, Int.ofNat 9093781, Int.ofNat 582503, Int.negSucc 17447804, Int.negSucc 11972723, Int.ofNat 20208419, Int.ofNat 35443732,
    Int.ofNat 1710050, Int.negSucc 51314650, Int.negSucc 64427391, Int.ofNat 92973473, Int.negSucc 774589473, Int.ofNat 5578326309, Int.negSucc 22771719701, Int.ofNat 64000028577,
    Int.negSucc 110895764312, Int.ofNat 67589365443, Int.ofNat 174432129140, Int.negSucc 556142965800, Int.ofNat 839049473552, Int.negSucc 871365250797, Int.ofNat 750683726071, Int.negSucc 647338869838
],
  [
    Int.negSucc 8355193877884, Int.negSucc 4380910014948, Int.ofNat 25059307849962, Int.negSucc 1949298423744, Int.negSucc 26960031898362, Int.ofNat 17255594797217, Int.ofNat 9113112501950, Int.negSucc 15014115728199,
    Int.ofNat 3822970350452, Int.ofNat 3806344259516, Int.negSucc 3153438868007, Int.ofNat 595308870662, Int.ofNat 369532382628, Int.negSucc 291130819384, Int.ofNat 100771927595, Int.negSucc 21550522093,
    Int.ofNat 2961079375, Int.negSucc 241314695, Int.ofNat 10074380, Int.negSucc 640947, Int.negSucc 2194644, Int.negSucc 91028, Int.ofNat 2657430, Int.ofNat 3172646,
    Int.ofNat 2528782, Int.negSucc 4206347, Int.negSucc 8612232, Int.ofNat 2103136, Int.ofNat 8547992, Int.negSucc 1005645, Int.negSucc 4834708, Int.ofNat 1667115,
    Int.ofNat 4237795, Int.negSucc 1629179, Int.negSucc 9718538, Int.negSucc 2896575, Int.ofNat 18108049, Int.ofNat 18584008, Int.negSucc 16284506, Int.negSucc 46378121,
    Int.negSucc 20248444, Int.ofNat 54943092, Int.ofNat 107305305, Int.negSucc 125810367, Int.ofNat 1380845721, Int.negSucc 9391402998, Int.ofNat 37367071822, Int.negSucc 101964903944,
    Int.ofNat 166294409592, Int.negSucc 71198769867, Int.negSucc 343046759586, Int.ofNat 950775265108, Int.negSucc 1356118964049, Int.ofNat 1339835651253, Int.negSucc 1093852721908, Int.ofNat 904770743848
],
  [
    Int.ofNat 1856671288976, Int.ofNat 1813132632426, Int.negSucc 6318975862354, Int.negSucc 1083808239989, Int.ofNat 7933722861725, Int.negSucc 3323445651642, Int.negSucc 3888176425887, Int.ofNat 3994857499888,
    Int.negSucc 203961505372, Int.negSucc 1483862688852, Int.ofNat 825947508053, Int.negSucc 22466543883, Int.negSucc 173863279266, Int.ofNat 99495504949, Int.negSucc 30585722352, Int.ofNat 6038160474,
    Int.negSucc 776896313, Int.ofNat 58792265, Int.negSucc 2434988, Int.ofNat 465483, Int.ofNat 1199377, Int.ofNat 1339111, Int.ofNat 338849, Int.negSucc 667246,
    Int.negSucc 1366343, Int.negSucc 962276, Int.ofNat 1561344, Int.ofNat 1764356, Int.negSucc 1147696, Int.negSucc 1568841, Int.ofNat 170030, Int.ofNat 358614,
    Int.negSucc 290790, Int.ofNat 1467136, Int.ofNat 3426705, Int.negSucc 1688262, Int.negSucc 9752693, Int.negSucc 5310697, Int.ofNat 13785369, Int.ofNat 24161109,
    Int.ofNat 617959, Int.negSucc 40452397, Int.negSucc 50387968, Int.ofNat 78954971, Int.negSucc 637301084, Int.ofNat 4573576301, Int.negSucc 18651570287, Int.ofNat 52231798936,
    Int.negSucc 89558535000, Int.ofNat 50832329539, Int.ofNat 153002206268, Int.negSucc 471015466429, Int.ofNat 704600080587, Int.negSucc 729113742982, Int.ofNat 626910913686, Int.negSucc 539803322861
],
  [
    Int.ofNat 2327353287414, Int.ofNat 976547336164, Int.negSucc 6762562515774, Int.ofNat 983898915704, Int.ofNat 6945048953927, Int.negSucc 4955068369046, Int.negSucc 1996530564878, Int.ofNat 3990215978368,
    Int.negSucc 1252316139167, Int.negSucc 874659846392, Int.ofNat 841795537720, Int.negSucc 197633798914, Int.negSucc 76309620664, Int.ofNat 70988544223, Int.negSucc 25690759443, Int.ofNat 5642431417,
    Int.negSucc 786434598, Int.ofNat 69050455, Int.negSucc 1928800, Int.negSucc 1871010, Int.negSucc 4676426, Int.negSucc 4041261, Int.negSucc 5676, Int.ofNat 2875740,
    Int.ofNat 5583725, Int.ofNat 1847064, Int.negSucc 6925307, Int.negSucc 3473160, Int.ofNat 5310433, Int.ofNat 2413303, Int.negSucc 2659495, Int.negSucc 535626,
    Int.ofNat 622910, Int.negSucc 2169777, Int.negSucc 799121, Int.ofNat 5520194, Int.ofNat 5105888, Int.negSucc 6157636, Int.negSucc 14085764, Int.negSucc 3335244,
    Int.ofNat 19230008, Int.ofNat 25101548, Int.ofNat 1278596, Int.negSucc 64506910, Int.ofNat 266865434, Int.negSucc 2138139049, Int.ofNat 9795538715, Int.negSucc 30669729273,
    Int.ofNat 64458993471, Int.negSucc 75917479222, Int.ofNat 3594824199, Int.ofNat 160618216067, Int.negSucc 329216767748, Int.ofNat 412447591956, Int.negSucc 416458867313, Int.ofNat 399594709083
],
  [
    Int.negSucc 446231068454, Int.ofNat 11813226440, Int.ofNat 1119426894295, Int.negSucc 548449890656, Int.negSucc 873890361235, Int.ofNat 1074105019318, Int.negSucc 57332858979, Int.negSucc 612879129736,
    Int.ofNat 394992556638, Int.ofNat 17069606773, Int.negSucc 132788797923, Int.ofNat 64474140222, Int.negSucc 7277592892, Int.negSucc 5334474609, Int.ofNat 2978707903, Int.negSucc 786676020,
    Int.ofNat 122371223, Int.negSucc 10903450, Int.ofNat 2066736, Int.ofNat 2088052, Int.ofNat 1771587, Int.negSucc 41264, Int.negSucc 1349544, Int.negSucc 1593328,
    Int.negSucc 1085954, Int.ofNat 1543008, Int.ofNat 1731993, Int.negSucc 1473799, Int.negSucc 1183452, Int.ofNat 1099207, Int.ofNat 407142, Int.negSucc 377407,
    Int.ofNat 1129951, Int.ofNat 467603, Int.negSucc 3823608, Int.negSucc 2831926, Int.ofNat 6225473, Int.ofNat 8913041, Int.negSucc 3685107, Int.negSucc 16766788,
    Int.negSucc 9391985, Int.ofNat 15402224, Int.ofNat 29896279, Int.negSucc 8689911, Int.ofNat 162799439, Int.negSucc 1171129660, Int.ofNat 4281739673, Int.negSucc 10569221244,
    Int.ofNat 12737430412, Int.ofNat 11596193494, Int.negSucc 77555739499, Int.ofNat 157055846105, Int.negSucc 194230309995, Int.ofNat 169427108241, Int.negSucc 118737185936, Int.ofNat 83929582700
],
  [
    Int.ofNat 6134824429404, Int.ofNat 2859933045389, Int.negSucc 18081535701531, Int.ofNat 2075957497890, Int.ofNat 18972077164214, Int.negSucc 12889194796858, Int.negSucc 5900845081530, Int.ofNat 10747225570257,
    Int.negSucc 3082654117413, Int.negSucc 2524181212973, Int.ofNat 2263002671454, Int.negSucc 484166620733, Int.negSucc 232231967739, Int.ofNat 198957697100, Int.negSucc 70507566748, Int.ofNat 15293326798,
    Int.negSucc 2123672523, Int.ofNat 174042204, Int.negSucc 8602583, Int.negSucc 765019, Int.ofNat 1031335, Int.ofNat 483205, Int.negSucc 1263518, Int.negSucc 1761243,
    Int.negSucc 1914200, Int.ofNat 2203887, Int.ofNat 6548697, Int.negSucc 475207, Int.negSucc 6706308, Int.ofNat 611, Int.ofNat 4046733, Int.negSucc 1071397,
    Int.negSucc 4264406, Int.ofNat 981692, Int.ofNat 9810207, Int.ofNat 3811909, Int.negSucc 17392768, Int.negSucc 18836692, Int.ofNat 14660063, Int.ofNat 43574435,
    Int.ofNat 19389604, Int.negSucc 49117274, Int.negSucc 94729841, Int.ofNat 98333603, Int.negSucc 1108436321, Int.ofNat 7579596720, Int.negSucc 30000656414, Int.ofNat 81426063752,
    Int.negSucc 131035175505, Int.ofNat 49349927864, Int.ofNat 290665837820, Int.negSucc 782638113751, Int.ofNat 1104441538796, Int.negSucc 1082153743764, Int.ofNat 875515988804, Int.negSucc 718304419791
],
  [
    Int.negSucc 6514489433163, Int.negSucc 3748260992565, Int.ofNat 19836002827982, Int.negSucc 919336342690, Int.negSucc 21790690055030, Int.ofNat 13252753347721, Int.ofNat 7843453546120, Int.negSucc 11968290771919,
    Int.ofNat 2725740840397, Int.ofNat 3220551738700, Int.negSucc 2508594413370, Int.ofNat 420837814199, Int.ofNat 324402248022, Int.negSucc 240764223124, Int.ofNat 81813450031, Int.negSucc 17298540254,
    Int.ofNat 2354544824, Int.negSucc 190833571, Int.ofNat 8294959, Int.ofNat 558707, Int.negSucc 176870, Int.ofNat 144312, Int.ofNat 839793, Int.ofNat 925151,
    Int.ofNat 485053, Int.negSucc 1738603, Int.negSucc 3496323, Int.ofNat 504716, Int.ofNat 3806727, Int.ofNat 129521, Int.negSucc 2055720, Int.ofNat 737377,
    Int.ofNat 2818509, Int.negSucc 1072048, Int.negSucc 8620995, Int.negSucc 3010467, Int.ofNat 16792235, Int.ofNat 18193520, Int.negSucc 14995099, Int.negSucc 45177890,
    Int.negSucc 19782237, Int.ofNat 53589130, Int.ofNat 99799595, Int.negSucc 103854680, Int.ofNat 1139340805, Int.negSucc 7829786606, Int.ofNat 30968529937, Int.negSucc 83923972489,
    Int.ofNat 134297236100, Int.negSucc 46959541452, Int.negSucc 309939411848, Int.ofNat 824254443877, Int.negSucc 1159704357048, Int.ofNat 1135632428337, Int.negSucc 919054702896, Int.ofNat 753979681473
]
]

private def cd_LL_l2a_c6_fst_p5 : List (List Int) := [
  [
    Int.negSucc 731710469883, Int.ofNat 533934002427, Int.ofNat 1374537943564, Int.negSucc 1828786236669, Int.negSucc 237396647155, Int.ofNat 2069554703399, Int.negSucc 1238588719312, Int.negSucc 594645310084,
    Int.ofNat 1040207095691, Int.negSucc 364142412056, Int.negSucc 139158991125, Int.ofNat 172087899441, Int.negSucc 67890049023, Int.ofNat 12536845621, Int.negSucc 128243559, Int.negSucc 522938520,
    Int.ofNat 127670778, Int.negSucc 17045783, Int.ofNat 191368, Int.ofNat 1068197, Int.ofNat 2814395, Int.ofNat 3152148, Int.ofNat 897627, Int.negSucc 1301719,
    Int.negSucc 3377237, Int.negSucc 2644504, Int.ofNat 3047105, Int.ofNat 3792369, Int.negSucc 1946747, Int.negSucc 2892969, Int.ofNat 490964, Int.ofNat 920920,
    Int.ofNat 122524, Int.ofNat 2108419, Int.ofNat 2205899, Int.negSucc 4531312, Int.negSucc 9008661, Int.ofNat 426546, Int.ofNat 17246680, Int.ofNat 17849862,
    Int.negSucc 11290666, Int.negSucc 42150133, Int.negSucc 32392027, Int.ofNat 84707091, Int.negSucc 507085899, Int.ofNat 3835114088, Int.negSucc 16271349053, Int.ofNat 47447424769,
    Int.negSucc 88010094327, Int.ofNat 71020878394, Int.ofNat 90990121770, Int.negSucc 372837332963, Int.ofNat 607966954972, Int.negSucc 671552677268, Int.ofNat 614616882463, Int.negSucc 553591389169
],
  [
    Int.ofNat 1921311058211, Int.ofNat 152583295172, Int.negSucc 4999374650113, Int.ofNat 1993229700165, Int.ofNat 4224272821871, Int.negSucc 4491517465204, Int.negSucc 199733410728, Int.ofNat 2785850989331,
    Int.negSucc 1538350979650, Int.negSucc 226127144369, Int.ofNat 598664122472, Int.negSucc 249243025269, Int.ofNat 8595497323, Int.ofNat 31485259973, Int.negSucc 14826188143, Int.ofNat 3686323642,
    Int.negSucc 556978405, Int.ofNat 51308799, Int.negSucc 3439750, Int.negSucc 3305370, Int.negSucc 4458684, Int.negSucc 2621672, Int.ofNat 827436, Int.ofNat 2946720,
    Int.ofNat 4189387, Int.ofNat 447619, Int.negSucc 4635729, Int.negSucc 1403382, Int.ofNat 3050500, Int.ofNat 1012067, Int.negSucc 1008037, Int.negSucc 323955,
    Int.negSucc 1457866, Int.negSucc 2098205, Int.ofNat 3420471, Int.ofNat 7120327, Int.negSucc 1780012, Int.negSucc 12635591, Int.negSucc 7818865, Int.ofNat 10552907,
    Int.ofNat 22303668, Int.ofNat 9067530, Int.negSucc 20977019, Int.negSucc 45134701, Int.ofNat 83023348, Int.negSucc 784403982, Int.ofNat 4399494080, Int.negSucc 15841188497,
    Int.ofNat 40047201461, Int.negSucc 65645421883, Int.ofNat 55804479748, Int.ofNat 15689019176, Int.negSucc 120766920857, Int.ofNat 203745931368, Int.negSucc 243354845378, Int.ofNat 254983794421
],
  [
    Int.negSucc 1769390982759, Int.negSucc 398388103052, Int.ofNat 4834835051550, Int.negSucc 1369454392424, Int.negSucc 4488947273397, Int.ofNat 3980882423738, Int.ofNat 757715939677, Int.negSucc 2770495088358,
    Int.ofNat 1219429675588, Int.ofNat 404800216630, Int.negSucc 590532520377, Int.ofNat 196152051757, Int.ofNat 20168442127, Int.negSucc 39672043723, Int.ofNat 16168045784, Int.negSucc 3777510278,
    Int.ofNat 552063914, Int.negSucc 45882253, Int.ofNat 4746700, Int.ofNat 2448995, Int.ofNat 669798, Int.negSucc 1206020, Int.negSucc 1181279, Int.negSucc 620955,
    Int.ofNat 770088, Int.ofNat 1520944, Int.negSucc 2034589, Int.negSucc 2414034, Int.ofNat 2375432, Int.ofNat 1829007, Int.negSucc 1756320, Int.negSucc 177356,
    Int.ofNat 3142317, Int.negSucc 150705, Int.negSucc 8061808, Int.negSucc 3639817, Int.ofNat 14013126, Int.ofNat 15371424, Int.negSucc 11747983, Int.negSucc 33762991,
    Int.negSucc 13097363, Int.ofNat 37601222, Int.ofNat 63679319, Int.negSucc 51929089, Int.ofNat 575613056, Int.negSucc 4063758810, Int.ofNat 15937345974, Int.negSucc 42858947995,
    Int.ofNat 67105104873, Int.negSucc 16951759369, Int.negSucc 175434435553, Int.ofNat 447330193048, Int.negSucc 620135361120, Int.ofNat 601123482283, Int.negSucc 481231392156, Int.ofNat 390499754674
],
  [
    Int.ofNat 5689695040025, Int.ofNat 2947120238513, Int.negSucc 17032925834809, Int.ofNat 1392816935194, Int.ofNat 18277444240075, Int.negSucc 11774559556348, Int.negSucc 6126739133946, Int.ofNat 10198608547807,
    Int.negSucc 2632374326572, Int.negSucc 2565015559573, Int.ofNat 2142769105852, Int.negSucc 410494033923, Int.negSucc 247584096769, Int.ofNat 196737289718, Int.negSucc 68267339668, Int.ofNat 14621847800,
    Int.negSucc 2011834957, Int.ofNat 162792922, Int.negSucc 8137690, Int.negSucc 314577, Int.ofNat 1896965, Int.ofNat 1393118, Int.negSucc 998438, Int.negSucc 2138694,
    Int.negSucc 2869068, Int.ofNat 1388095, Int.ofNat 7221812, Int.ofNat 613087, Int.negSucc 7022391, Int.negSucc 822600, Int.ofNat 4010465, Int.negSucc 764051,
    Int.negSucc 3981732, Int.ofNat 1605317, Int.ofNat 9916119, Int.ofNat 2160689, Int.negSucc 19184313, Int.negSucc 17615479, Int.ofNat 19169972, Int.ofNat 46683718,
    Int.ofNat 14891573, Int.negSucc 59487261, Int.negSucc 99910513, Int.ofNat 120106770, Int.negSucc 1215310321, Int.ofNat 8419452563, Int.negSucc 33668708983, Int.ofNat 92413818234,
    Int.negSucc 152395361363, Int.ofNat 69427723331, Int.ofNat 304800877211, Int.negSucc 861208123632, Int.ofNat 1241077720492, Int.negSucc 1239781086238, Int.ofNat 1025333853744, Int.negSucc 856674298446
],
  [
    Int.negSucc 4164541197242, Int.negSucc 3142169509881, Int.ofNat 13346834891025, Int.ofNat 760255452788, Int.negSucc 15654340505468, Int.ofNat 8016037347953, Int.ofNat 6668389481460, Int.negSucc 8233312479567,
    Int.ofNat 1167618297927, Int.ofNat 2625266027478, Int.negSucc 1714169684746, Int.ofNat 171072002302, Int.ofNat 289009818008, Int.negSucc 184853407369, Int.ofNat 59583605270, Int.negSucc 12167772581,
    Int.ofNat 1610996285, Int.negSucc 127361592, Int.ofNat 4258642, Int.negSucc 1086150, Int.negSucc 1241345, Int.negSucc 292038, Int.ofNat 809806, Int.ofNat 1294195,
    Int.ofNat 904844, Int.negSucc 1066611, Int.negSucc 2267020, Int.ofNat 204567, Int.ofNat 2009115, Int.ofNat 286976, Int.negSucc 590550, Int.ofNat 280138,
    Int.ofNat 458742, Int.negSucc 1521125, Int.negSucc 3648107, Int.ofNat 1002562, Int.ofNat 9842398, Int.ofNat 7077867, Int.negSucc 12476523, Int.negSucc 26731485,
    Int.negSucc 5846995, Int.ofNat 40552774, Int.ofNat 61921625, Int.negSucc 88565917, Int.ofNat 817846276, Int.negSucc 5699040163, Int.ofNat 22977565825, Int.negSucc 63546889369,
    Int.ofNat 106370176007, Int.negSucc 53292510415, Int.negSucc 199916066440, Int.ofNat 583476347098, Int.negSucc 853160713464, Int.ofNat 864319340034, Int.negSucc 726383801708, Int.ofNat 614836234556
],
  [
    Int.negSucc 3633736404502, Int.negSucc 19947324418, Int.ofNat 9214636635764, Int.negSucc 4254368729044, Int.negSucc 7367055081857, Int.ofNat 8656503694660, Int.negSucc 217834377754, Int.negSucc 5057091508062,
    Int.ofNat 3115013103147, Int.ofNat 223670465157, Int.negSucc 1091930272757, Int.ofNat 506325964327, Int.negSucc 45540539099, Int.negSucc 48430620997, Int.ofNat 25423205141, Int.negSucc 6568840067,
    Int.ofNat 1020425866, Int.negSucc 91722613, Int.ofNat 6551547, Int.ofNat 2961245, Int.ofNat 1779602, Int.ofNat 1277194, Int.ofNat 864827, Int.negSucc 170890,
    Int.negSucc 530378, Int.negSucc 2560341, Int.negSucc 3666737, Int.ofNat 1943565, Int.ofNat 4774520, Int.negSucc 1496446, Int.negSucc 3903583, Int.ofNat 1377875,
    Int.ofNat 4923196, Int.ofNat 1489762, Int.negSucc 7770437, Int.negSucc 8390815, Int.ofNat 7769684, Int.ofNat 17502973, Int.ofNat 2741369, Int.negSucc 20008070,
    Int.negSucc 24900569, Int.ofNat 492543, Int.ofNat 41536040, Int.ofNat 11159082, Int.ofNat 290202891, Int.negSucc 1707634643, Int.ofNat 5723132217, Int.negSucc 12500806249,
    Int.ofNat 9331030019, Int.ofNat 31951440392, Int.negSucc 118809929533, Int.ofNat 200423885212, Int.negSucc 206723211398, Int.ofNat 132177290527, Int.negSucc 40631078965, Int.negSucc 12843377490
],
  [
    Int.ofNat 6332657711650, Int.ofNat 2065238954253, Int.negSucc 17872798573939, Int.ofNat 3745738047894, Int.ofNat 17534511375132, Int.negSucc 13847873497630, Int.negSucc 4124331024415, Int.ofNat 10402149752706,
    Int.negSucc 3865988895296, Int.negSucc 1932132803332, Int.ofNat 2204780737266, Int.negSucc 616348323767, Int.negSucc 142639172035, Int.ofNat 168582503661, Int.negSucc 64121614945, Int.ofNat 14468861166,
    Int.negSucc 2064700140, Int.ofNat 174388459, Int.negSucc 10217567, Int.negSucc 3740640, Int.negSucc 2580921, Int.negSucc 1214878, Int.negSucc 163451, Int.ofNat 860068,
    Int.ofNat 1220362, Int.ofNat 1788742, Int.ofNat 2654662, Int.negSucc 895122, Int.negSucc 4030929, Int.ofNat 417328, Int.ofNat 3223240, Int.negSucc 1109951,
    Int.negSucc 5441104, Int.negSucc 890801, Int.ofNat 12106693, Int.ofNat 9411452, Int.negSucc 17622288, Int.negSucc 27430818, Int.ofNat 7357009, Int.ofNat 47633563,
    Int.ofNat 34519489, Int.negSucc 36525955, Int.negSucc 99384870, Int.ofNat 48038916, Int.negSucc 879011305, Int.ofNat 5859381436, Int.negSucc 22161734677, Int.ofNat 57075860288,
    Int.negSucc 80375797121, Int.negSucc 9699572995, Int.ofNat 292737089826, Int.negSucc 657054743750, Int.ofNat 849303599502, Int.negSucc 764676347262, Int.ofNat 556550042569, Int.negSucc 412756825127
],
  [
    Int.negSucc 1484033775921, Int.negSucc 1722246515313, Int.ofNat 5295048859655, Int.ofNat 1359364753405, Int.negSucc 6974136677520, Int.ofNat 2491474200036, Int.ofNat 3714017978935, Int.negSucc 3408618521250,
    Int.negSucc 46132290481, Int.ofNat 1393684898151, Int.negSucc 701271620467, Int.negSucc 17544340016, Int.ofNat 168738751648, Int.negSucc 90831225064, Int.ofNat 27108753016, Int.negSucc 5233422621,
    Int.ofNat 658640519, Int.negSucc 48987286, Int.ofNat 2540314, Int.ofNat 659961, Int.ofNat 281171, Int.negSucc 1110777, Int.negSucc 1455495, Int.negSucc 788455,
    Int.ofNat 20878, Int.ofNat 2327106, Int.ofNat 1256137, Int.negSucc 2719263, Int.negSucc 1304953, Int.ofNat 2283658, Int.ofNat 1195067, Int.negSucc 826189,
    Int.ofNat 10982, Int.negSucc 1084517, Int.negSucc 4190479, Int.ofNat 666297, Int.ofNat 11227556, Int.ofNat 8247951, Int.negSucc 14323123, Int.negSucc 29530490,
    Int.negSucc 4102115, Int.ofNat 45165216, Int.ofNat 58519615, Int.negSucc 73723016, Int.ofNat 608719854, Int.negSucc 4425529631, Int.ofNat 17840937190, Int.negSucc 49344238935,
    Int.ofNat 82049806064, Int.negSucc 36804044911, Int.negSucc 170381115180, Int.ofNat 482789670947, Int.negSucc 703279758726, Int.ofNat 714752216286, Int.negSucc 604079061132, Int.ofNat 512750537885
]
]

private def cd_LL_l2a_c6_fst_p6 : List (List Int) := [
  [
    Int.negSucc 2754157980539, Int.ofNat 1009028263759, Int.ofNat 6069277465891, Int.negSucc 5075062559229, Int.negSucc 3215619971892, Int.ofNat 7186087553181, Int.negSucc 2436869573389, Int.negSucc 3031906654660,
    Int.ofNat 3149455739538, Int.negSucc 608401316577, Int.negSucc 675475932761, Int.ofNat 518017880934, Int.negSucc 146513675510, Int.ofNat 5756552560, Int.ofNat 9273611355, Int.negSucc 3455668130,
    Int.ofNat 628025731, Int.negSucc 62822086, Int.ofNat 5630309, Int.ofNat 3671947, Int.ofNat 2932573, Int.ofNat 2194956, Int.ofNat 861972, Int.negSucc 903681,
    Int.negSucc 1677755, Int.negSucc 2974322, Int.negSucc 2332889, Int.ofNat 2874913, Int.ofNat 3836748, Int.negSucc 2333954, Int.negSucc 3724957, Int.ofNat 1566185,
    Int.ofNat 4997970, Int.ofNat 2510277, Int.negSucc 6489224, Int.negSucc 10134769, Int.ofNat 3053444, Int.ofNat 16309220, Int.ofNat 10662087, Int.negSucc 8832807,
    Int.negSucc 27038704, Int.negSucc 21384214, Int.ofNat 17590105, Int.ofNat 57938500, Int.negSucc 58531569, Int.ofNat 807666434, Int.negSucc 4666794279, Int.ofNat 16979044763,
    Int.negSucc 42637578912, Int.ofNat 66266320257, Int.negSucc 44093234748, Int.negSucc 50592211197, Int.ofNat 179524636480, Int.negSucc 276087660318, Int.ofNat 317800563767, Int.negSucc 326436586876
],
  [
    Int.ofNat 2186898967886, Int.negSucc 424370538643, Int.negSucc 5156539600569, Int.ofNat 3349110396520, Int.ofNat 3427358154958, Int.negSucc 5478854464203, Int.ofNat 1097692610334, Int.ofNat 2705878138320,
    Int.negSucc 2212432800362, Int.ofNat 196292224170, Int.ofNat 593333684028, Int.negSucc 362443172180, Int.ofNat 75278846739, Int.ofNat 11028350893, Int.negSucc 11036677826, Int.ofNat 3305561244,
    Int.negSucc 551519208, Int.ofNat 51653209, Int.negSucc 5812023, Int.negSucc 4201166, Int.negSucc 2996982, Int.negSucc 619147, Int.ofNat 1016608, Int.ofNat 1868234,
    Int.ofNat 1374839, Int.negSucc 263617, Int.ofNat 487138, Int.ofNat 550043, Int.negSucc 1746251, Int.negSucc 319259, Int.ofNat 2088348, Int.negSucc 407311,
    Int.negSucc 4332591, Int.negSucc 1541479, Int.ofNat 8696148, Int.ofNat 8287194, Int.negSucc 10755463, Int.negSucc 19691637, Int.ofNat 1397066, Int.ofNat 27884105,
    Int.ofNat 24472149, Int.negSucc 13307174, Int.negSucc 51509854, Int.negSucc 5421584, Int.negSucc 274882170, Int.ofNat 1767991229, Int.negSucc 5964059017, Int.ofNat 13156716998,
    Int.negSucc 9855959225, Int.negSucc 35931707820, Int.ofNat 135593671582, Int.negSucc 235062849857, Int.ofNat 254559208943, Int.negSucc 182600445686, Int.ofNat 86098224027, Int.negSucc 26946500398
],
  [
    Int.ofNat 47338981566, Int.negSucc 608947419293, Int.ofNat 424746492698, Int.ofNat 1155974948539, Int.negSucc 1314929148593, Int.negSucc 482175944015, Int.ofNat 1355287061189, Int.negSucc 413680868095,
    Int.negSucc 508110395915, Int.ofNat 460286690904, Int.negSucc 77103756817, Int.negSucc 86025678040, Int.ofNat 67087843304, Int.negSucc 24607169484, Int.ofNat 5610594859, Int.negSucc 821558003,
    Int.ofNat 72466966, Int.negSucc 2361822, Int.ofNat 811175, Int.ofNat 721556, Int.ofNat 319762, Int.negSucc 1139291, Int.negSucc 1543495, Int.negSucc 916091,
    Int.ofNat 55395, Int.ofNat 2525128, Int.ofNat 1502385, Int.negSucc 2698327, Int.negSucc 1582073, Int.ofNat 2109980, Int.ofNat 1197408, Int.negSucc 875180,
    Int.negSucc 213888, Int.negSucc 686787, Int.negSucc 2553023, Int.ofNat 801587, Int.ofNat 7303039, Int.ofNat 4615760, Int.negSucc 10037291, Int.negSucc 18486623,
    Int.negSucc 434226, Int.ofNat 30126550, Int.ofNat 33830478, Int.negSucc 44411485, Int.ofNat 319655411, Int.negSucc 2412833989, Int.ofNat 9814096346, Int.negSucc 27406763780,
    Int.ofNat 46333977377, Int.negSucc 22475272000, Int.negSucc 92724289370, Int.ofNat 269929591849, Int.negSucc 399198186416, Int.ofNat 412319767054, Int.negSucc 354791672732, Int.ofNat 305122547462
],
  [
    Int.negSucc 750549371373, Int.ofNat 1493537884814, Int.ofNat 565507381133, Int.negSucc 3584741313224, Int.ofNat 1940867024411, Int.ofNat 2702323025644, Int.negSucc 3366665594070, Int.ofNat 126160750787,
    Int.ofNat 1796677195384, Int.negSucc 1091239521538, Int.negSucc 3259637023, Int.ofNat 301000331150, Int.negSucc 173209852606, Int.ofNat 52097134542, Int.negSucc 9366497711, Int.ofNat 870830777,
    Int.negSucc 1116086, Int.negSucc 8324303, Int.ofNat 2743567, Int.ofNat 2551629, Int.ofNat 1775367, Int.ofNat 1159487, Int.ofNat 450662, Int.negSucc 570551,
    Int.negSucc 744183, Int.negSucc 1672308, Int.negSucc 1909975, Int.ofNat 1615059, Int.ofNat 2829260, Int.negSucc 1451734, Int.negSucc 2760310, Int.ofNat 980120,
    Int.ofNat 3425771, Int.ofNat 1838188, Int.negSucc 3732559, Int.negSucc 6628602, Int.ofNat 400692, Int.ofNat 8973988, Int.ofNat 8712852, Int.negSucc 335394,
    Int.negSucc 15303140, Int.negSucc 21366253, Int.negSucc 1733423, Int.ofNat 52941669, Int.negSucc 193935494, Int.ofNat 1600759479, Int.negSucc 7301373905, Int.ofNat 22619418943,
    Int.negSucc 46255700188, Int.ofNat 49404357199, Int.ofNat 14885481848, Int.negSucc 148547381849, Int.ofNat 279877920247, Int.negSucc 340137456168, Int.ofNat 337625512686, Int.negSucc 320396494663
],
  [
    Int.ofNat 183137370373, Int.negSucc 1271520800364, Int.ofNat 671845853896, Int.ofNat 2513746080952, Int.negSucc 2569027453322, Int.negSucc 1214895514839, Int.ofNat 2832397330844, Int.negSucc 737493676694,
    Int.negSucc 1138002779204, Int.ofNat 954807199641, Int.negSucc 133191233170, Int.negSucc 192738114511, Int.ofNat 141570138269, Int.negSucc 50340128319, Int.ofNat 11141914389, Int.negSucc 1561102377,
    Int.ofNat 128740704, Int.negSucc 5069608, Int.negSucc 2557834, Int.negSucc 2788127, Int.negSucc 1707059, Int.negSucc 146462, Int.ofNat 667206, Int.ofNat 1092012,
    Int.ofNat 457836, Int.negSucc 307335, Int.ofNat 876139, Int.ofNat 472966, Int.negSucc 1604437, Int.negSucc 146385, Int.ofNat 1792143, Int.negSucc 268775,
    Int.negSucc 2952800, Int.negSucc 1248153, Int.ofNat 4766804, Int.ofNat 5312792, Int.negSucc 4509278, Int.negSucc 10241339, Int.negSucc 1775785, Int.ofNat 10200371,
    Int.ofNat 12751925, Int.ofNat 2056646, Int.negSucc 15199098, Int.negSucc 23660491, Int.ofNat 25461820, Int.negSucc 269654749, Int.ofNat 1744428676, Int.negSucc 6684463629,
    Int.ofNat 17886505302, Int.negSucc 31184200502, Int.ofNat 29553308164, Int.ofNat 1488505758, Int.negSucc 51645181214, Int.ofNat 94791431973, Int.negSucc 117937959500, Int.ofNat 125870102968
],
  [
    Int.ofNat 238660262587, Int.ofNat 176645071109, Int.negSucc 761466463045, Int.negSucc 37469855313, Int.ofNat 887791926561, Int.negSucc 460040646902, Int.negSucc 373800486754, Int.ofNat 467228708098,
    Int.negSucc 68645736403, Int.negSucc 147541897154, Int.ofNat 97202115319, Int.negSucc 9984728477, Int.negSucc 16265702277, Int.ofNat 10464360364, Int.negSucc 3383580695, Int.ofNat 691692669,
    Int.negSucc 91998347, Int.ofNat 7781310, Int.ofNat 602891, Int.ofNat 897517, Int.ofNat 479270, Int.negSucc 496708, Int.negSucc 834621, Int.negSucc 638147,
    Int.negSucc 38803, Int.ofNat 1220223, Int.ofNat 489857, Int.negSucc 1303660, Int.negSucc 386717, Int.ofNat 946575, Int.ofNat 146208, Int.negSucc 341568,
    Int.ofNat 483891, Int.ofNat 8344, Int.negSucc 1857752, Int.negSucc 698525, Int.ofNat 3558749, Int.ofNat 3552084, Int.negSucc 3449993, Int.negSucc 8534985,
    Int.negSucc 2156832, Int.ofNat 10605206, Int.ofNat 14162396, Int.negSucc 10348090, Int.ofNat 91071565, Int.negSucc 699018948, Int.ofNat 2739762451, Int.negSucc 7367473619,
    Int.ofNat 11369653718, Int.negSucc 1540788674, Int.negSucc 34680375701, Int.ofNat 85741252213, Int.negSucc 118703367320, Int.ofNat 116220254631, Int.negSucc 94509571041, Int.ofNat 77490540882
],
  [
    Int.negSucc 116131280484, Int.ofNat 760482822327, Int.negSucc 385445367243, Int.negSucc 1511133724314, Int.ofNat 1524464534023, Int.ofNat 741048976192, Int.negSucc 1695147307553, Int.ofNat 433654864064,
    Int.ofNat 685486764256, Int.negSucc 570944417722, Int.ofNat 78151014543, Int.ofNat 115957220370, Int.negSucc 84687740045, Int.ofNat 30009599256, Int.negSucc 6615805871, Int.ofNat 922361514,
    Int.negSucc 74854557, Int.ofNat 2533039, Int.ofNat 798786, Int.ofNat 831912, Int.ofNat 452432, Int.ofNat 413230, Int.ofNat 359219, Int.ofNat 7779,
    Int.negSucc 50725, Int.negSucc 869986, Int.negSucc 1221658, Int.ofNat 808760, Int.ofNat 1518523, Int.negSucc 727947, Int.negSucc 1342767, Int.ofNat 463918,
    Int.ofNat 1382281, Int.ofNat 728653, Int.negSucc 1098753, Int.negSucc 2442007, Int.negSucc 714828, Int.ofNat 2487846, Int.ofNat 4238696, Int.ofNat 2555472,
    Int.negSucc 4897079, Int.negSucc 11719674, Int.negSucc 6044372, Int.ofNat 24838809, Int.negSucc 118358033, Int.ofNat 932569787, Int.negSucc 4045764276, Int.ofNat 11999792012,
    Int.negSucc 22797048194, Int.ofNat 19491306810, Int.ofNat 21373994589, Int.negSucc 95181309765, Int.ofNat 159724011271, Int.negSucc 181158707813, Int.ofNat 170188072124, Int.negSucc 155939077748
],
  [
    Int.negSucc 141954736474, Int.negSucc 947640364082, Int.ofNat 1205630217528, Int.ofNat 1544608338432, Int.negSucc 2476323913428, Int.negSucc 240426313793, Int.ofNat 2091182295859, Int.negSucc 936914407912,
    Int.negSucc 607787193370, Int.ofNat 727715754578, Int.negSucc 182969045623, Int.negSucc 104509450597, Int.ofNat 101812766695, Int.negSucc 41158391886, Int.ofNat 10235735100, Int.negSucc 1664937217,
    Int.ofNat 173616669, Int.negSucc 10724440, Int.negSucc 1006564, Int.negSucc 1297277, Int.negSucc 625162, Int.negSucc 63861, Int.ofNat 94388, Int.ofNat 286582,
    Int.negSucc 44946, Int.ofNat 170164, Int.ofNat 1103743, Int.negSucc 40608, Int.negSucc 1426066, Int.ofNat 183013, Int.ofNat 1338289, Int.negSucc 271279,
    Int.negSucc 1667193, Int.negSucc 720365, Int.ofNat 2055290, Int.ofNat 2737063, Int.negSucc 1107370, Int.negSucc 4136557, Int.negSucc 2361627, Int.ofNat 1530422,
    Int.ofNat 5549820, Int.ofNat 6406571, Int.negSucc 280686, Int.negSucc 19807163, Int.ofNat 80468848, Int.negSucc 629256695, Int.ofNat 2840843303, Int.negSucc 8705537267,
    Int.ofNat 17521726451, Int.negSucc 18136179237, Int.negSucc 7041047452, Int.ofNat 57980472547, Int.negSucc 106927178414, Int.ofNat 128221232402, Int.negSucc 125981154163, Int.ofNat 118906168369
]
]

def cd_LL_l2a_c6_fst_M : List (List Int) := cd_LL_l2a_c6_fst_p0 ++ cd_LL_l2a_c6_fst_p1 ++ cd_LL_l2a_c6_fst_p2 ++ cd_LL_l2a_c6_fst_p3 ++ cd_LL_l2a_c6_fst_p4 ++ cd_LL_l2a_c6_fst_p5 ++ cd_LL_l2a_c6_fst_p6
def cd_LL_l2a_c6_fst : List (List Int) × Nat := (cd_LL_l2a_c6_fst_M, 3643713725912675)

private def cd_LL_l2a_c6_snd_p0 : List (List Int) := [
  [
    Int.negSucc 579684, Int.negSucc 117422, Int.negSucc 1078339, Int.negSucc 10670, Int.negSucc 588561, Int.ofNat 186612, Int.ofNat 692986, Int.ofNat 243962,
    Int.ofNat 1482305, Int.negSucc 155341, Int.negSucc 1452335, Int.ofNat 28983, Int.ofNat 585183, Int.ofNat 2889, Int.negSucc 148135, Int.ofNat 1111,
    Int.ofNat 26331, Int.negSucc 1483, Int.negSucc 3137, Int.ofNat 312, Int.ofNat 266, Int.negSucc 36, Int.negSucc 16, Int.ofNat 2,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 726985, Int.ofNat 471184, Int.negSucc 1187619, Int.negSucc 245097, Int.negSucc 233973, Int.negSucc 1372684, Int.ofNat 1262532, Int.negSucc 1256749,
    Int.ofNat 1386193, Int.ofNat 1309311, Int.negSucc 1424595, Int.negSucc 475857, Int.ofNat 571052, Int.ofNat 83743, Int.negSucc 137530, Int.negSucc 2589,
    Int.ofNat 20923, Int.negSucc 1405, Int.negSucc 2131, Int.ofNat 278, Int.ofNat 154, Int.negSucc 29, Int.negSucc 8, Int.ofNat 2,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1042231, Int.negSucc 222910, Int.negSucc 1944483, Int.ofNat 1235, Int.negSucc 1075559, Int.ofNat 403620, Int.ofNat 1233106, Int.ofNat 490982,
    Int.ofNat 2683427, Int.negSucc 351659, Int.negSucc 2623290, Int.ofNat 85093, Int.ofNat 1054916, Int.negSucc 2705, Int.negSucc 266595, Int.ofNat 3083,
    Int.ofNat 47403, Int.negSucc 2779, Int.negSucc 5651, Int.ofNat 571, Int.ofNat 480, Int.negSucc 66, Int.negSucc 30, Int.ofNat 5,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1004448, Int.ofNat 13037, Int.negSucc 1594252, Int.negSucc 1188980, Int.negSucc 134972, Int.negSucc 2840843, Int.ofNat 2088871, Int.negSucc 1890488,
    Int.ofNat 2081951, Int.ofNat 2990175, Int.negSucc 2464735, Int.negSucc 1343909, Int.ofNat 1074753, Int.ofNat 307883, Int.negSucc 277589, Int.negSucc 34758,
    Int.ofNat 45929, Int.ofNat 930, Int.negSucc 5103, Int.ofNat 243, Int.ofNat 408, Int.negSucc 40, Int.negSucc 24, Int.ofNat 3,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 433156, Int.negSucc 226009, Int.negSucc 826634, Int.negSucc 25262, Int.negSucc 498020, Int.ofNat 330943, Int.ofNat 497940, Int.ofNat 407453,
    Int.ofNat 1209587, Int.negSucc 291782, Int.negSucc 1200370, Int.ofNat 78467, Int.ofNat 486263, Int.negSucc 6733, Int.negSucc 123489, Int.ofNat 1251,
    Int.ofNat 22295, Int.negSucc 1195, Int.negSucc 2696, Int.ofNat 255, Int.ofNat 232, Int.negSucc 30, Int.negSucc 14, Int.ofNat 2,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1236451, Int.negSucc 739290, Int.negSucc 1918115, Int.negSucc 2415593, Int.ofNat 21368, Int.negSucc 4484201, Int.ofNat 2941894, Int.negSucc 2421022,
    Int.ofNat 2776687, Int.ofNat 4941585, Int.negSucc 3617835, Int.negSucc 2405540, Int.ofNat 1655497, Int.ofNat 592534, Int.negSucc 443473, Int.negSucc 77892,
    Int.ofNat 76453, Int.ofNat 4375, Int.negSucc 8821, Int.ofNat 146, Int.ofNat 732, Int.negSucc 51, Int.negSucc 45, Int.ofNat 5,
    Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 986361, Int.negSucc 372225, Int.ofNat 1811330, Int.negSucc 398858, Int.ofNat 960026, Int.negSucc 343274, Int.negSucc 1077455, Int.negSucc 11573,
    Int.negSucc 2246016, Int.ofNat 437724, Int.ofNat 2022363, Int.negSucc 250571, Int.negSucc 769167, Int.ofNat 67633, Int.ofNat 186108, Int.negSucc 16005,
    Int.negSucc 31543, Int.ofNat 3744, Int.ofNat 3601, Int.negSucc 556, Int.negSucc 294, Int.ofNat 56, Int.ofNat 17, Int.negSucc 4,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 367828, Int.negSucc 754069, Int.negSucc 545065, Int.negSucc 1363647, Int.ofNat 119661, Int.negSucc 1964553, Int.ofNat 1115692, Int.negSucc 739693,
    Int.ofNat 983837, Int.ofNat 2292275, Int.negSucc 1484686, Int.negSucc 1217440, Int.ofNat 724045, Int.ofNat 321038, Int.negSucc 202956, Int.negSucc 47267,
    Int.ofNat 36748, Int.ofNat 3519, Int.negSucc 4419, Int.negSucc 59, Int.ofNat 380, Int.negSucc 16, Int.negSucc 24, Int.ofNat 2,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c6_snd_p1 : List (List Int) := [
  [
    Int.ofNat 1591020, Int.negSucc 407444, Int.ofNat 2981279, Int.negSucc 778823, Int.ofNat 1728065, Int.negSucc 1200532, Int.negSucc 1612117, Int.negSucc 584575,
    Int.negSucc 3821788, Int.ofNat 1358956, Int.ofNat 3422105, Int.negSucc 672578, Int.negSucc 1294762, Int.ofNat 166615, Int.ofNat 312297, Int.negSucc 32594,
    Int.negSucc 53655, Int.ofNat 6764, Int.ofNat 6217, Int.negSucc 973, Int.negSucc 514, Int.ofNat 97, Int.ofNat 31, Int.negSucc 7,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1747180, Int.ofNat 772256, Int.ofNat 2771631, Int.ofNat 2838626, Int.ofNat 184520, Int.ofNat 5428672, Int.negSucc 3871323, Int.ofNat 3016330,
    Int.negSucc 3920611, Int.negSucc 5942987, Int.ofNat 4890607, Int.ofNat 2863295, Int.negSucc 2196205, Int.negSucc 698900, Int.ofNat 581786, Int.ofNat 89280,
    Int.negSucc 99753, Int.negSucc 4238, Int.ofNat 11460, Int.negSucc 322, Int.negSucc 947, Int.ofNat 76, Int.ofNat 58, Int.negSucc 7,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1751012, Int.ofNat 891715, Int.negSucc 3260857, Int.ofNat 1174815, Int.negSucc 1862285, Int.ofNat 1326988, Int.ofNat 1707494, Int.ofNat 316784,
    Int.ofNat 3997164, Int.negSucc 1621359, Int.negSucc 3427275, Int.ofNat 897870, Int.ofNat 1252059, Int.negSucc 241607, Int.negSucc 292627, Int.ofNat 47347,
    Int.ofNat 48645, Int.negSucc 8453, Int.negSucc 5470, Int.ofNat 1094, Int.ofNat 439, Int.negSucc 102, Int.negSucc 26, Int.ofNat 7,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1017621, Int.negSucc 361812, Int.negSucc 1625980, Int.negSucc 1508616, Int.negSucc 150397, Int.negSucc 2966357, Int.ofNat 2190289, Int.negSucc 1692212,
    Int.ofNat 2270141, Int.ofNat 3228515, Int.negSucc 2779749, Int.negSucc 1540639, Int.ofNat 1237251, Int.ofNat 372862, Int.negSucc 325790, Int.negSucc 46647,
    Int.ofNat 55604, Int.ofNat 1969, Int.negSucc 6363, Int.ofNat 214, Int.ofNat 524, Int.negSucc 44, Int.negSucc 32, Int.ofNat 4,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 723697, Int.negSucc 465905, Int.ofNat 1345853, Int.negSucc 569156, Int.ofNat 769235, Int.negSucc 582533, Int.negSucc 683159, Int.negSucc 80662,
    Int.negSucc 1611552, Int.ofNat 733453, Int.ofNat 1342621, Int.negSucc 422687, Int.negSucc 478418, Int.ofNat 116808, Int.ofNat 109215, Int.negSucc 22678,
    Int.negSucc 17732, Int.ofNat 3773, Int.ofNat 1950, Int.negSucc 461, Int.negSucc 153, Int.ofNat 41, Int.ofNat 8, Int.negSucc 2,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 297130, Int.ofNat 111875, Int.ofNat 475896, Int.ofNat 440625, Int.ofNat 47242, Int.ofNat 855876, Int.negSucc 637580, Int.ofNat 482541,
    Int.negSucc 667138, Int.negSucc 933516, Int.ofNat 816160, Int.ofNat 447137, Int.negSucc 363244, Int.negSucc 108556, Int.ofNat 95691, Int.ofNat 13633,
    Int.negSucc 16362, Int.negSucc 575, Int.ofNat 1875, Int.negSucc 63, Int.negSucc 154, Int.ofNat 13, Int.ofNat 9, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 172854, Int.ofNat 126715, Int.negSucc 321360, Int.ofNat 150273, Int.negSucc 184306, Int.ofNat 147098, Int.ofNat 158969, Int.ofNat 12975,
    Int.ofNat 378909, Int.negSucc 187999, Int.negSucc 309001, Int.ofNat 110447, Int.ofNat 107989, Int.negSucc 30905, Int.negSucc 24187, Int.ofNat 5954,
    Int.ofNat 3852, Int.negSucc 950, Int.negSucc 415, Int.ofNat 112, Int.ofNat 31, Int.negSucc 9, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 54753, Int.negSucc 24178, Int.negSucc 87714, Int.negSucc 84521, Int.negSucc 8566, Int.negSucc 159593, Int.ofNat 118460, Int.negSucc 87489,
    Int.ofNat 124308, Int.ofNat 175031, Int.negSucc 153083, Int.negSucc 84615, Int.ofNat 68385, Int.ofNat 20706, Int.negSucc 18072, Int.negSucc 2637,
    Int.ofNat 3103, Int.ofNat 117, Int.negSucc 357, Int.ofNat 11, Int.ofNat 29, Int.negSucc 2, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c6_snd_p2 : List (List Int) := [
  [
    Int.ofNat 27597, Int.negSucc 21930, Int.ofNat 51316, Int.negSucc 25675, Int.ofNat 29552, Int.negSucc 24612, Int.negSucc 24855, Int.negSucc 1543,
    Int.negSucc 59873, Int.ofNat 31696, Int.ofNat 48050, Int.negSucc 18805, Int.negSucc 16541, Int.ofNat 5295, Int.ofNat 3648, Int.negSucc 1014,
    Int.negSucc 572, Int.ofNat 157, Int.ofNat 60, Int.negSucc 18, Int.negSucc 4, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7057, Int.ofNat 3764, Int.ofNat 11292, Int.ofNat 11583, Int.ofNat 1025, Int.ofNat 21113, Int.negSucc 15498, Int.ofNat 11151,
    Int.negSucc 16242, Int.negSucc 23322, Int.ofNat 20220, Int.ofNat 11409, Int.negSucc 9085, Int.negSucc 2820, Int.ofNat 2412, Int.ofNat 366,
    Int.negSucc 416, Int.negSucc 17, Int.ofNat 48, Int.negSucc 1, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3177, Int.ofNat 2657, Int.negSucc 5911, Int.ofNat 3098, Int.negSucc 3419, Int.ofNat 2948, Int.ofNat 2813, Int.ofNat 154,
    Int.ofNat 6849, Int.negSucc 3809, Int.negSucc 5432, Int.ofNat 2270, Int.ofNat 1848, Int.negSucc 641, Int.negSucc 403, Int.ofNat 122,
    Int.ofNat 62, Int.negSucc 18, Int.negSucc 6, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 675, Int.negSucc 435, Int.negSucc 1078, Int.negSucc 1192, Int.negSucc 86, Int.negSucc 2093, Int.ofNat 1512, Int.negSucc 1059,
    Int.ofNat 1579, Int.ofNat 2331, Int.negSucc 1992, Int.negSucc 1155, Int.ofNat 901, Int.ofNat 288, Int.negSucc 240, Int.negSucc 38,
    Int.ofNat 41, Int.ofNat 1, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 276, Int.negSucc 238, Int.ofNat 514, Int.negSucc 278, Int.ofNat 299, Int.negSucc 265, Int.negSucc 241, Int.negSucc 14,
    Int.negSucc 594, Int.ofNat 343, Int.ofNat 467, Int.negSucc 204, Int.negSucc 157, Int.ofNat 57, Int.ofNat 34, Int.negSucc 10,
    Int.negSucc 5, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 50, Int.ofNat 38, Int.ofNat 79, Int.ofNat 95, Int.ofNat 5, Int.ofNat 161, Int.negSucc 114, Int.ofNat 78,
    Int.negSucc 118, Int.negSucc 181, Int.ofNat 152, Int.ofNat 90, Int.negSucc 69, Int.negSucc 22, Int.ofNat 18, Int.ofNat 3,
    Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 18, Int.ofNat 16, Int.negSucc 35, Int.ofNat 19, Int.negSucc 20, Int.ofNat 18, Int.ofNat 16, Int.ofNat 1,
    Int.ofNat 40, Int.negSucc 24, Int.negSucc 31, Int.ofNat 14, Int.ofNat 10, Int.negSucc 4, Int.negSucc 2, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 4, Int.negSucc 6, Int.negSucc 0, Int.negSucc 9, Int.ofNat 6, Int.negSucc 4,
    Int.ofNat 7, Int.ofNat 11, Int.negSucc 9, Int.negSucc 5, Int.ofNat 4, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c6_snd_p3 : List (List Int) := [
  [
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 2, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c6_snd_p4 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c6_snd_p5 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c6_snd_p6 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def cd_LL_l2a_c6_snd_M : List (List Int) := cd_LL_l2a_c6_snd_p0 ++ cd_LL_l2a_c6_snd_p1 ++ cd_LL_l2a_c6_snd_p2 ++ cd_LL_l2a_c6_snd_p3 ++ cd_LL_l2a_c6_snd_p4 ++ cd_LL_l2a_c6_snd_p5 ++ cd_LL_l2a_c6_snd_p6
def cd_LL_l2a_c6_snd : List (List Int) × Nat := (cd_LL_l2a_c6_snd_M, 24368200012)

def cd_LL_l2a_c6 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LL_l2a_c6_fst, cd_LL_l2a_c6_snd)
theorem cert_cd_LL_l2a_c6 :
    bTube2DPairEq (fBuildCdChunk true true 24 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      cd_LL_l2a_c6 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

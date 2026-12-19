import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_C2a2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_ccc3_p0 : List (List Int) := [
  [
    Int.ofNat 7590618977707, Int.negSucc 14107198411544, Int.ofNat 11221119259703, Int.negSucc 7389099766529, Int.ofNat 3652925852022, Int.negSucc 837436958554, Int.negSucc 701007753780, Int.ofNat 1093988726823,
    Int.negSucc 781843837760, Int.ofNat 257527051871, Int.ofNat 134614890374, Int.negSucc 271969288208, Int.ofNat 206855658446, Int.negSucc 62898978568, Int.negSucc 56089442395, Int.ofNat 106821802565,
    Int.negSucc 98857241266, Int.ofNat 64262967190, Int.negSucc 30749010968, Int.ofNat 10538359646, Int.negSucc 2891570313, Int.ofNat 1828767955, Int.negSucc 2161387182, Int.ofNat 1617060704,
    Int.negSucc 229284972, Int.negSucc 1082216865, Int.ofNat 1579798432, Int.negSucc 1150760438, Int.ofNat 237515023, Int.ofNat 531572820, Int.negSucc 754275643, Int.ofNat 458821054,
    Int.ofNat 10903764, Int.negSucc 298573717, Int.ofNat 280412399, Int.negSucc 81689983, Int.negSucc 91043063, Int.ofNat 125808180, Int.negSucc 54638520, Int.negSucc 25221078,
    Int.ofNat 49811309, Int.negSucc 25158751, Int.negSucc 7034192, Int.ofNat 18570237, Int.negSucc 10293277, Int.negSucc 1377888, Int.ofNat 6467426, Int.negSucc 5442422,
    Int.ofNat 806974, Int.ofNat 3125867, Int.negSucc 4688215, Int.ofNat 1181253, Int.ofNat 5891230, Int.negSucc 2459615, Int.negSucc 4846055, Int.ofNat 1416465,
    Int.ofNat 2371398, Int.negSucc 617400, Int.negSucc 335211, Int.ofNat 556098, Int.negSucc 531311, Int.negSucc 712371, Int.ofNat 584837, Int.ofNat 827283,
    Int.negSucc 212539, Int.negSucc 782421, Int.negSucc 375257, Int.ofNat 279360, Int.ofNat 542327, Int.ofNat 313207, Int.negSucc 24581, Int.negSucc 161601,
    Int.negSucc 146016, Int.negSucc 77658, Int.negSucc 19784, Int.ofNat 2315, Int.ofNat 7205, Int.ofNat 5081, Int.ofNat 2420, Int.ofNat 997
],
  [
    Int.ofNat 5799643061878, Int.negSucc 10972486525650, Int.ofNat 9260716165095, Int.negSucc 6904586283008, Int.ofNat 4452137642471, Int.negSucc 2371490086670, Int.ofNat 921161860789, Int.negSucc 122100920386,
    Int.negSucc 177694618146, Int.ofNat 194786459387, Int.negSucc 114779036107, Int.ofNat 44811914833, Int.negSucc 16429580930, Int.ofNat 17296843679, Int.negSucc 25015733907, Int.ofNat 26473593726,
    Int.negSucc 20734893858, Int.ofNat 12903572752, Int.negSucc 7480374086, Int.ofNat 5564626589, Int.negSucc 5644311171, Int.ofNat 5655596692, Int.negSucc 4447247032, Int.ofNat 2111886976,
    Int.ofNat 446812421, Int.negSucc 2200411156, Int.ofNat 2568750809, Int.negSucc 1686478604, Int.ofNat 267843758, Int.ofNat 840571553, Int.negSucc 1143905820, Int.ofNat 717681618,
    Int.negSucc 36879317, Int.negSucc 410396463, Int.ofNat 433927485, Int.negSucc 174975415, Int.negSucc 91611740, Int.ofNat 185852555, Int.negSucc 114028858, Int.negSucc 6142628,
    Int.ofNat 69524554, Int.negSucc 55618879, Int.ofNat 8098751, Int.ofNat 24997520, Int.negSucc 25819467, Int.ofNat 8179634, Int.ofNat 8929490, Int.negSucc 15051636,
    Int.ofNat 6728374, Int.ofNat 5635129, Int.negSucc 12144920, Int.ofNat 4476765, Int.ofNat 12247920, Int.negSucc 6606557, Int.negSucc 9044911, Int.ofNat 3599475,
    Int.ofNat 3936552, Int.negSucc 1309352, Int.negSucc 123821, Int.ofNat 878436, Int.negSucc 1292316, Int.negSucc 1165507, Int.ofNat 1183538, Int.ofNat 1502471,
    Int.negSucc 355926, Int.negSucc 1534613, Int.negSucc 807003, Int.ofNat 593994, Int.ofNat 1096131, Int.ofNat 600003, Int.negSucc 39349, Int.negSucc 325958,
    Int.negSucc 294821, Int.negSucc 150863, Int.negSucc 41090, Int.ofNat 5580, Int.ofNat 14283, Int.ofNat 10091, Int.ofNat 4869, Int.ofNat 1949
],
  [
    Int.negSucc 8945044422942, Int.ofNat 16429760306527, Int.negSucc 12520561326306, Int.ofNat 7378665665576, Int.negSucc 2466288352495, Int.negSucc 1063825294299, Int.ofNat 2729093810239, Int.negSucc 2750757516552,
    Int.ofNat 1801138399371, Int.negSucc 632248445264, Int.negSucc 225420598259, Int.ofNat 582081218472, Int.negSucc 528258209709, Int.ofNat 280430401894, Int.negSucc 34924775162, Int.negSucc 107237689335,
    Int.ofNat 139305537568, Int.negSucc 105306124101, Int.ofNat 54314264445, Int.negSucc 15681046931, Int.negSucc 3220001790, Int.ofNat 7547758956, Int.negSucc 5119190324, Int.ofNat 1363039957,
    Int.ofNat 1318304517, Int.negSucc 2393442247, Int.ofNat 2138566124, Int.negSucc 1133650995, Int.ofNat 25300004, Int.ofNat 687676864, Int.negSucc 819417622, Int.ofNat 508263352,
    Int.negSucc 61543098, Int.negSucc 245452030, Int.ofNat 301882527, Int.negSucc 167587781, Int.negSucc 12758092, Int.ofNat 116244447, Int.negSucc 107834587, Int.ofNat 32295368,
    Int.ofNat 36499008, Int.negSucc 54749563, Int.ofNat 27668074, Int.ofNat 10636955, Int.negSucc 27740355, Int.ofNat 18232694, Int.ofNat 3308344, Int.negSucc 17528882,
    Int.ofNat 11817846, Int.ofNat 3897233, Int.negSucc 14189109, Int.ofNat 6958064, Int.ofNat 12051746, Int.negSucc 8231476, Int.negSucc 8089407, Int.ofNat 4177367,
    Int.ofNat 3114299, Int.negSucc 1226896, Int.ofNat 321181, Int.ofNat 571573, Int.negSucc 1430075, Int.negSucc 903419, Int.ofNat 1163217, Int.ofNat 1378922,
    Int.negSucc 303315, Int.negSucc 1534582, Int.negSucc 832828, Int.ofNat 646869, Int.ofNat 1097846, Int.ofNat 571250, Int.negSucc 36903, Int.negSucc 332061,
    Int.negSucc 294723, Int.negSucc 145535, Int.negSucc 41312, Int.ofNat 6898, Int.ofNat 14121, Int.ofNat 10000, Int.ofNat 4825, Int.ofNat 1886
],
  [
    Int.negSucc 13925217569665, Int.ofNat 26061148773344, Int.negSucc 21206403158498, Int.ofNat 14624769031811, Int.negSucc 7972596628703, Int.ofNat 2642502278931, Int.ofNat 642862876926, Int.negSucc 1919272304725,
    Int.ofNat 1771622776719, Int.negSucc 975140911027, Int.ofNat 169860399869, Int.ofNat 308140536985, Int.negSucc 418426407604, Int.ofNat 295352109567, Int.negSucc 108046484153, Int.negSucc 30515885132,
    Int.ofNat 86286160332, Int.negSucc 79540823737, Int.ofNat 47211270959, Int.negSucc 16907965250, Int.negSucc 537465763, Int.ofNat 6203276173, Int.negSucc 5304763544, Int.ofNat 2269508256,
    Int.ofNat 520916469, Int.negSucc 2141123621, Int.ofNat 2408549844, Int.negSucc 1602914438, Int.ofNat 343465149, Int.ofNat 671635435, Int.negSucc 1011828254, Int.ofNat 704583508,
    Int.negSucc 123796774, Int.negSucc 310373844, Int.ofNat 396015752, Int.negSucc 207929723, Int.negSucc 35546127, Int.ofNat 157824833, Int.negSucc 126380402, Int.ofNat 21961100,
    Int.ofNat 54750328, Int.negSucc 61630246, Int.ofNat 21819234, Int.ofNat 18573119, Int.negSucc 29549819, Int.ofNat 14753473, Int.ofNat 6498666, Int.negSucc 17457098,
    Int.ofNat 9956506, Int.ofNat 4890099, Int.negSucc 13690951, Int.ofNat 6336734, Int.ofNat 12213110, Int.negSucc 8259459, Int.negSucc 8396986, Int.ofNat 4510461,
    Int.ofNat 3321232, Int.negSucc 1521607, Int.ofNat 281511, Int.ofNat 718095, Int.negSucc 1508239, Int.negSucc 932841, Int.ofNat 1280892, Int.ofNat 1356297,
    Int.negSucc 405237, Int.negSucc 1520071, Int.negSucc 782045, Int.ofNat 663379, Int.ofNat 1105745, Int.ofNat 552203, Int.negSucc 58958, Int.negSucc 331812,
    Int.negSucc 293053, Int.negSucc 141483, Int.negSucc 37899, Int.ofNat 7068, Int.ofNat 14596, Int.ofNat 9642, Int.ofNat 4778, Int.ofNat 1791
],
  [
    Int.negSucc 5505049100011, Int.ofNat 10940743935716, Int.negSucc 10635286115085, Int.ofNat 9874306887721, Int.negSucc 8486926340947, Int.ofNat 6507851403489, Int.negSucc 4219455773563, Int.ofNat 2051789916619,
    Int.negSucc 400880006317, Int.negSucc 530240897027, Int.ofNat 786156788044, Int.negSucc 595592503854, Int.ofNat 241632067723, Int.ofNat 58019480000, Int.negSucc 207240113910, Int.ofNat 217232538908,
    Int.negSucc 152410603313, Int.ofNat 76673199122, Int.negSucc 25096165590, Int.ofNat 3056601486, Int.ofNat 64877235, Int.ofNat 3113271505, Int.negSucc 5071773721, Int.ofNat 3911981905,
    Int.negSucc 926724850, Int.negSucc 1843952516, Int.ofNat 3024928259, Int.negSucc 2397983900, Int.ofNat 739137148, Int.ofNat 790555669, Int.negSucc 1375248724, Int.ofNat 964038988,
    Int.negSucc 126977683, Int.negSucc 468357928, Int.ofNat 527982099, Int.negSucc 215917865, Int.negSucc 110197614, Int.ofNat 218238506, Int.negSucc 124293157, Int.negSucc 16819865,
    Int.ofNat 80401709, Int.negSucc 54785994, Int.ofNat 1110492, Int.ofNat 27885226, Int.negSucc 22468412, Int.ofNat 4209815, Int.ofNat 8560740, Int.negSucc 11905615,
    Int.ofNat 5285998, Int.ofNat 4028307, Int.negSucc 10177406, Int.ofNat 5134709, Int.ofNat 10786293, Int.negSucc 7019787, Int.negSucc 8505759, Int.ofNat 3902226,
    Int.ofNat 4030818, Int.negSucc 1439712, Int.negSucc 335628, Int.ofNat 895559, Int.negSucc 1238638, Int.negSucc 1152455, Int.ofNat 1310635, Int.ofNat 1500863,
    Int.negSucc 574156, Int.negSucc 1581109, Int.negSucc 640312, Int.ofNat 682171, Int.ofNat 1082163, Int.ofNat 551714, Int.negSucc 95599, Int.negSucc 337033,
    Int.negSucc 282825, Int.negSucc 140113, Int.negSucc 32122, Int.ofNat 7626, Int.ofNat 14577, Int.ofNat 9602, Int.ofNat 4475, Int.ofNat 1763
],
  [
    Int.ofNat 10657317812301, Int.negSucc 19320579579253, Int.ofNat 14012880454257, Int.negSucc 7122493758012, Int.ofNat 708050179574, Int.ofNat 3648369997694, Int.negSucc 5348701807630, Int.ofNat 4800991984497,
    Int.negSucc 3027228966083, Int.ofNat 1113749378696, Int.ofNat 216026852303, Int.negSucc 749838299963, Int.ofNat 672562638114, Int.negSucc 326549450394, Int.negSucc 621256613, Int.ofNat 174205854919,
    Int.negSucc 197403745955, Int.ofNat 139869353428, Int.negSucc 70264780312, Int.ofNat 24135922351, Int.negSucc 5339390354, Int.ofNat 2554999016, Int.negSucc 4038381380, Int.ofNat 3888338299,
    Int.negSucc 1528668325, Int.negSucc 1259413602, Int.ofNat 2777558812, Int.negSucc 2489703582, Int.ofNat 1004596612, Int.ofNat 548208847, Int.negSucc 1280764655, Int.ofNat 1020781035,
    Int.negSucc 246094495, Int.negSucc 385471047, Int.ofNat 520947664, Int.negSucc 258085046, Int.negSucc 69045243, Int.ofNat 206647160, Int.negSucc 137071868, Int.negSucc 435241,
    Int.ofNat 74299783, Int.negSucc 58466744, Int.ofNat 6943566, Int.ofNat 25334459, Int.negSucc 23386976, Int.ofNat 6150084, Int.ofNat 7342319, Int.negSucc 11899651,
    Int.ofNat 6096667, Int.ofNat 3160813, Int.negSucc 9982895, Int.ofNat 6050087, Int.ofNat 10145606, Int.negSucc 7749796, Int.negSucc 8034709, Int.ofNat 4355970,
    Int.ofNat 3858332, Int.negSucc 1611341, Int.negSucc 287100, Int.ofNat 890204, Int.negSucc 1298753, Int.negSucc 1084534, Int.ofNat 1410098, Int.ofNat 1444006,
    Int.negSucc 691790, Int.negSucc 1582421, Int.negSucc 555821, Int.ofNat 736779, Int.ofNat 1073892, Int.ofNat 515270, Int.negSucc 123827, Int.negSucc 343694,
    Int.negSucc 275189, Int.negSucc 132961, Int.negSucc 27787, Int.ofNat 9264, Int.ofNat 14324, Int.ofNat 9486, Int.ofNat 4158, Int.ofNat 1694
],
  [
    Int.ofNat 16400322409612, Int.negSucc 31163403880648, Int.ofNat 26629160444324, Int.negSucc 20209024484898, Int.ofNat 13231254663060, Int.negSucc 6950853180667, Int.ofNat 2226948369894, Int.ofNat 629372139536,
    Int.negSucc 1811026671922, Int.ofNat 1826538057979, Int.negSucc 1263595639709, Int.ofNat 598192325838, Int.negSucc 102645286227, Int.negSucc 146636095117, Int.ofNat 199524244358, Int.negSucc 149964512835,
    Int.ofNat 77307912480, Int.negSucc 23285287056, Int.negSucc 3355290299, Int.ofNat 10745064761, Int.negSucc 9683255087, Int.ofNat 6863552829, Int.negSucc 4474350974, Int.ofNat 2471249044,
    Int.negSucc 582492807, Int.negSucc 992769993, Int.ofNat 1826166995, Int.negSucc 1718658434, Int.ofNat 905106101, Int.ofNat 80237666, Int.negSucc 717751244, Int.ofNat 779828130,
    Int.negSucc 400930894, Int.negSucc 71720867, Int.ofNat 332554147, Int.negSucc 293979782, Int.ofNat 83233224, Int.ofNat 101081382, Int.negSucc 145731528, Int.ofNat 71392994,
    Int.ofNat 24197645, Int.negSucc 64382469, Int.ofNat 41510938, Int.ofNat 4190940, Int.negSucc 29241444, Int.ofNat 22838191, Int.negSucc 616410, Int.negSucc 16679841,
    Int.ofNat 14158674, Int.ofNat 722431, Int.negSucc 13273411, Int.ofNat 10178050, Int.ofNat 9678375, Int.negSucc 10806268, Int.negSucc 6297374, Int.ofNat 5724884,
    Int.ofNat 2383785, Int.negSucc 1712692, Int.ofNat 544220, Int.ofNat 429446, Int.negSucc 1622872, Int.negSucc 592570, Int.ofNat 1470518, Int.ofNat 1162017,
    Int.negSucc 689874, Int.negSucc 1547786, Int.negSucc 542332, Int.ofNat 846350, Int.ofNat 1071920, Int.ofNat 438950, Int.negSucc 138539, Int.negSucc 352175,
    Int.negSucc 270859, Int.negSucc 119103, Int.negSucc 25295, Int.ofNat 11657, Int.ofNat 14169, Int.ofNat 9020, Int.ofNat 3983, Int.ofNat 1518
],
  [
    Int.ofNat 5196582614972, Int.negSucc 11023299858147, Int.ofNat 12527191799681, Int.negSucc 13949789182055, Int.ofNat 14266072142284, Int.negSucc 12898643270033, Int.ofNat 9982730073670, Int.negSucc 6263558994306,
    Int.ofNat 2717702635536, Int.negSucc 122378317535, Int.negSucc 1211223773051, Int.ofNat 1447029812726, Int.negSucc 1030405217623, Int.ofNat 433429445865, Int.ofNat 27573252823, Int.negSucc 243925796930,
    Int.ofNat 259906541567, Int.negSucc 178250162942, Int.ofNat 85797782813, Int.negSucc 24199475523, Int.negSucc 2855762043, Int.ofNat 8561094804, Int.negSucc 6233655512, Int.ofNat 2958785425,
    Int.negSucc 660942693, Int.negSucc 774110184, Int.ofNat 1553822829, Int.negSucc 1637038831, Int.ofNat 1070801770, Int.negSucc 187571469, Int.negSucc 537073376, Int.ofNat 775589624,
    Int.negSucc 524628923, Int.ofNat 58771770, Int.ofNat 286658900, Int.negSucc 336435694, Int.ofNat 151665602, Int.ofNat 68134969, Int.negSucc 160754367, Int.ofNat 103824024,
    Int.ofNat 8028238, Int.negSucc 71746122, Int.ofNat 56625920, Int.negSucc 2146735, Int.negSucc 33792060, Int.ofNat 29668591, Int.negSucc 2678989, Int.negSucc 19382978,
    Int.ofNat 17287870, Int.ofNat 152443, Int.negSucc 14704116, Int.ofNat 12114053, Int.ofNat 9368245, Int.negSucc 12773379, Int.negSucc 5314995, Int.ofNat 6977863,
    Int.ofNat 1499228, Int.negSucc 2100968, Int.ofNat 1128606, Int.ofNat 258588, Int.negSucc 1948376, Int.negSucc 249758, Int.ofNat 1633463, Int.ofNat 898447,
    Int.negSucc 787083, Int.negSucc 1473581, Int.negSucc 481565, Int.ofNat 928796, Int.ofNat 1074083, Int.ofNat 359070, Int.negSucc 167901, Int.negSucc 352399,
    Int.negSucc 266474, Int.negSucc 104490, Int.negSucc 20742, Int.ofNat 12862, Int.ofNat 14646, Int.ofNat 8128, Int.ofNat 3917, Int.ofNat 1275
]
]

private def st_LHA_ccc3_p1 : List (List Int) := [
  [
    Int.negSucc 10632525200021, Int.ofNat 19194928007361, Int.negSucc 13634799339915, Int.ofNat 6276524195576, Int.ofNat 802067814283, Int.negSucc 5890505256495, Int.ofNat 8173551262123, Int.negSucc 7843615272638,
    Int.ofNat 5816593980260, Int.negSucc 3241089952076, Int.ofNat 1044707107505, Int.ofNat 308856562323, Int.negSucc 812965564753, Int.ofNat 741648842545, Int.negSucc 433032154285, Int.ofNat 136436689461,
    Int.ofNat 38474416014, Int.negSucc 92384248743, Int.ofNat 75820382964, Int.negSucc 39164966379, Int.ofNat 10463441320, Int.ofNat 3552291408, Int.negSucc 6899700062, Int.ofNat 5269873784,
    Int.negSucc 2295444561, Int.negSucc 366003716, Int.ofNat 1981255124, Int.negSucc 2268414249, Int.ofNat 1445291238, Int.negSucc 188209096, Int.negSucc 739744835, Int.ofNat 939698607,
    Int.negSucc 538148298, Int.negSucc 21424760, Int.ofNat 345824316, Int.negSucc 324358497, Int.ofNat 105417934, Int.ofNat 89754268, Int.negSucc 142346227, Int.ofNat 75154296,
    Int.ofNat 15387634, Int.negSucc 56363598, Int.ofNat 40301080, Int.negSucc 1290473, Int.negSucc 23014633, Int.ofNat 21419971, Int.negSucc 4638011, Int.negSucc 12260937,
    Int.ofNat 14043288, Int.negSucc 2822364, Int.negSucc 10445719, Int.ofNat 12167267, Int.ofNat 6412869, Int.negSucc 12001839, Int.negSucc 4192908, Int.ofNat 6396303,
    Int.ofNat 1616706, Int.negSucc 1830502, Int.ofNat 647995, Int.ofNat 194640, Int.negSucc 1639619, Int.negSucc 275732, Int.ofNat 1625378, Int.ofNat 929479,
    Int.negSucc 987327, Int.negSucc 1508262, Int.negSucc 268099, Int.ofNat 989964, Int.ofNat 1017005, Int.ofNat 318046, Int.negSucc 216716, Int.negSucc 356678,
    Int.negSucc 248137, Int.negSucc 96162, Int.negSucc 13051, Int.ofNat 13880, Int.ofNat 14373, Int.ofNat 7707, Int.ofNat 3519, Int.ofNat 1155
],
  [
    Int.negSucc 15460192919314, Int.ofNat 29879540209743, Int.negSucc 26831592700414, Int.ofNat 22041347158737, Int.negSucc 16040402484006, Int.ofNat 9637036314888, Int.negSucc 3784892735083, Int.negSucc 670127241998,
    Int.ofNat 3252926746657, Int.negSucc 3996496864618, Int.ofNat 3380447545898, Int.negSucc 2105134232656, Int.ofNat 818178356683, Int.ofNat 80084962281, Int.negSucc 485467285709, Int.ofNat 510310357743,
    Int.negSucc 348844533847, Int.ofNat 164746388538, Int.negSucc 41315941863, Int.negSucc 10382933914, Int.ofNat 16010006320, Int.negSucc 5228168788, Int.negSucc 4129336507, Int.ofNat 6829588950,
    Int.negSucc 4574210662, Int.ofNat 762727633, Int.ofNat 2071827824, Int.negSucc 2889326748, Int.ofNat 1958990089, Int.negSucc 334352719, Int.negSucc 869892079, Int.ofNat 1111880928,
    Int.negSucc 594883822, Int.negSucc 72881766, Int.ofNat 405074288, Int.negSucc 323459417, Int.ofNat 62132420, Int.ofNat 117235561, Int.negSucc 127434649, Int.ofNat 42202477,
    Int.ofNat 29264879, Int.negSucc 42061350, Int.ofNat 19200697, Int.ofNat 4097402, Int.negSucc 11988325, Int.ofNat 9586986, Int.negSucc 4140580, Int.negSucc 4254175,
    Int.ofNat 8398683, Int.negSucc 4851726, Int.negSucc 5046436, Int.ofNat 10923692, Int.ofNat 3379856, Int.negSucc 10470004, Int.negSucc 3451318, Int.ofNat 5698212,
    Int.ofNat 2114345, Int.negSucc 1784080, Int.negSucc 17055, Int.ofNat 382826, Int.negSucc 1329381, Int.negSucc 432114, Int.ofNat 1698120, Int.ofNat 967221,
    Int.negSucc 1267585, Int.negSucc 1498573, Int.negSucc 9541, Int.ofNat 1025967, Int.ofNat 949760, Int.ofNat 275349, Int.negSucc 271921, Int.negSucc 357650,
    Int.negSucc 225229, Int.negSucc 88323, Int.negSucc 4766, Int.ofNat 15016, Int.ofNat 13502, Int.ofNat 7560, Int.ofNat 2907, Int.ofNat 1116
],
  [
    Int.negSucc 4728705588702, Int.ofNat 10511372232522, Int.negSucc 13114826664912, Int.ofNat 15872832104004, Int.negSucc 17243238213123, Int.ofNat 16268775294531, Int.negSucc 12982110035955, Int.ofNat 8312606516306,
    Int.negSucc 3596590447187, Int.negSucc 19716515767, Int.ofNat 1986848275107, Int.negSucc 2418752061502, Int.ofNat 1866974091406, Int.negSucc 979753426834, Int.ofNat 231342377136, Int.ofNat 181198877064,
    Int.negSucc 287512192112, Int.ofNat 221684554537, Int.negSucc 113026425159, Int.ofNat 33473501991, Int.ofNat 1511298862, Int.negSucc 6490227625, Int.ofNat 733051186, Int.ofNat 4070095453,
    Int.negSucc 4667584298, Int.ofNat 2385414581, Int.ofNat 421927812, Int.negSucc 2111148098, Int.ofNat 2183942018, Int.negSucc 1104575445, Int.negSucc 192062164, Int.ofNat 914324229,
    Int.negSucc 834202666, Int.ofNat 281825070, Int.ofNat 224184242, Int.negSucc 376324496, Int.ofNat 214817683, Int.ofNat 21332048, Int.negSucc 138258569, Int.ofNat 105186997,
    Int.negSucc 12138074, Int.negSucc 46966569, Int.ofNat 45785335, Int.negSucc 11718989, Int.negSucc 15837409, Int.ofNat 20811619, Int.negSucc 9680984, Int.negSucc 6680440,
    Int.ofNat 13121363, Int.negSucc 6855310, Int.negSucc 5939729, Int.ofNat 13556665, Int.ofNat 1660619, Int.negSucc 12384276, Int.negSucc 1294979, Int.ofNat 6644989,
    Int.ofNat 691209, Int.negSucc 1887200, Int.ofNat 629228, Int.ofNat 10263, Int.negSucc 1536603, Int.ofNat 41479, Int.ofNat 1758524, Int.ofNat 617856,
    Int.negSucc 1357473, Int.negSucc 1380936, Int.ofNat 120946, Int.ofNat 1114276, Int.ofNat 895104, Int.ofNat 176152, Int.negSucc 300745, Int.negSucc 355719,
    Int.negSucc 208388, Int.negSucc 72138, Int.negSucc 101, Int.ofNat 16706, Int.ofNat 12689, Int.ofNat 6999, Int.ofNat 2506, Int.ofNat 973
],
  [
    Int.ofNat 9109937331701, Int.negSucc 16534887096593, Int.ofNat 11945622725133, Int.negSucc 5691670638304, Int.negSucc 625957628485, Int.ofNat 5556417449924, Int.negSucc 8221199850248, Int.ofNat 8501929142128,
    Int.negSucc 6949303229434, Int.ofNat 4481453692478, Int.negSucc 2014984065940, Int.ofNat 178209524848, Int.ofNat 802829531252, Int.negSucc 1043934300480, Int.ofNat 838933433631, Int.negSucc 488316102004,
    Int.ofNat 191235516881, Int.negSucc 21361059281, Int.negSucc 37111988539, Int.ofNat 34701903590, Int.negSucc 15714917371, Int.ofNat 2546865967, Int.ofNat 931438370, Int.ofNat 776162642,
    Int.negSucc 2757480474, Int.ofNat 2813069347, Int.negSucc 1198848947, Int.negSucc 755570197, Int.ofNat 1851846371, Int.negSucc 1665025049, Int.ofNat 610069346, Int.ofNat 472896324,
    Int.negSucc 921803171, Int.ofNat 644465996, Int.negSucc 50361803, Int.negSucc 357745405, Int.ofNat 363428031, Int.negSucc 109344792, Int.negSucc 123010162, Int.ofNat 168704894,
    Int.negSucc 66629381, Int.negSucc 44902321, Int.ofNat 75093345, Int.negSucc 32037764, Int.negSucc 19306625, Int.ofNat 34294634, Int.negSucc 16157230, Int.negSucc 10278179,
    Int.ofNat 18942734, Int.negSucc 8442684, Int.negSucc 7730523, Int.ofNat 16331685, Int.ofNat 262263, Int.negSucc 14712929, Int.ofNat 1087675, Int.ofNat 7967863,
    Int.negSucc 1187747, Int.negSucc 2138837, Int.ofNat 1668462, Int.negSucc 440742, Int.negSucc 1950108, Int.ofNat 703884, Int.ofNat 1855569, Int.ofNat 88149,
    Int.negSucc 1400621, Int.negSucc 1162234, Int.ofNat 205805, Int.ofNat 1194800, Int.ofNat 851402, Int.ofNat 45373, Int.negSucc 320183, Int.negSucc 342913,
    Int.negSucc 197144, Int.negSucc 50787, Int.ofNat 3072, Int.ofNat 17489, Int.ofNat 12586, Int.ofNat 5758, Int.ofNat 2435, Int.ofNat 691
],
  [
    Int.ofNat 11985074399738, Int.negSucc 23623803239608, Int.ofNat 22405867008954, Int.negSucc 19935829416655, Int.ofNat 15993470410747, Int.negSucc 10838653626887, Int.ofNat 5266216564480, Int.negSucc 343553493185,
    Int.negSucc 3022908892624, Int.ofNat 4448566928287, Int.negSucc 4172131334513, Int.ofNat 2872355269121, Int.negSucc 1329821986719, Int.ofNat 121784031209, Int.ofNat 517607474786, Int.negSucc 653769811819,
    Int.ofNat 501870371431, Int.negSucc 275260714225, Int.ofNat 101043665760, Int.negSucc 12664915265, Int.negSucc 12388452616, Int.ofNat 9688783988, Int.negSucc 3191130374, Int.ofNat 974119267,
    Int.negSucc 1791897926, Int.ofNat 2485759343, Int.negSucc 1669553340, Int.negSucc 72951555, Int.ofNat 1470532454, Int.negSucc 1725592739, Int.ofNat 940640384, Int.ofNat 153906736,
    Int.negSucc 806130323, Int.ofNat 737096253, Int.negSucc 216613886, Int.negSucc 259119542, Int.ofNat 376822243, Int.negSucc 180701496, Int.negSucc 71214818, Int.ofNat 168551403,
    Int.negSucc 96292236, Int.negSucc 22365394, Int.ofNat 75348981, Int.negSucc 44916445, Int.negSucc 10355884, Int.ofNat 35158174, Int.negSucc 22085604, Int.negSucc 6414406,
    Int.ofNat 19802639, Int.negSucc 11610708, Int.negSucc 5335247, Int.ofNat 17489847, Int.negSucc 3163531, Int.negSucc 14782602, Int.ofNat 3804740, Int.ofNat 7688345,
    Int.negSucc 2546294, Int.negSucc 1678054, Int.ofNat 1996989, Int.negSucc 980211, Int.negSucc 1836770, Int.ofNat 1187297, Int.ofNat 1717454, Int.negSucc 261610,
    Int.negSucc 1438436, Int.negSucc 1009880, Int.ofNat 382290, Int.ofNat 1253384, Int.ofNat 749681, Int.negSucc 57940, Int.negSucc 343293, Int.negSucc 329758,
    Int.negSucc 176312, Int.negSucc 33925, Int.ofNat 7398, Int.ofNat 17590, Int.ofNat 12175, Int.ofNat 4634, Int.ofNat 2294, Int.ofNat 449
],
  [
    Int.ofNat 3772971387038, Int.negSucc 8488704760786, Int.ofNat 10862593193278, Int.negSucc 13516910838495, Int.ofNat 15134322992703, Int.negSucc 14813686398287, Int.ofNat 12429002750658, Int.negSucc 8617533997805,
    Int.ofNat 4443562157507, Int.negSucc 932892756896, Int.negSucc 1295299773028, Int.ofNat 2157818386555, Int.negSucc 1995048706132, Int.ofNat 1324884784969, Int.negSucc 604026705304, Int.ofNat 94478255110,
    Int.ofNat 144622880910, Int.negSucc 182967999285, Int.ofNat 127292488226, Int.negSucc 58943423316, Int.ofNat 14427278929, Int.ofNat 3693492681, Int.negSucc 6626749767, Int.ofNat 4801383691,
    Int.negSucc 3004955193, Int.ofNat 1875117579, Int.negSucc 846239987, Int.negSucc 224105276, Int.ofNat 985384036, Int.negSucc 1125994682, Int.ofNat 704555421, Int.negSucc 77501132,
    Int.negSucc 373470472, Int.ofNat 465766210, Int.negSucc 265722790, Int.negSucc 15616880, Int.ofNat 183304345, Int.negSucc 173220332, Int.ofNat 52651300, Int.ofNat 58754232,
    Int.negSucc 86858836, Int.ofNat 41312256, Int.ofNat 19696187, Int.negSucc 43471553, Int.ofNat 23978984, Int.ofNat 8993389, Int.negSucc 25437464, Int.ofNat 13167689,
    Int.ofNat 8453990, Int.negSucc 16873094, Int.ofNat 6358883, Int.ofNat 13867635, Int.negSucc 9851005, Int.negSucc 9538713, Int.ofNat 5682054, Int.ofNat 4389425,
    Int.negSucc 1704550, Int.negSucc 520931, Int.ofNat 493598, Int.negSucc 974424, Int.negSucc 813184, Int.ofNat 898242, Int.ofNat 1418176, Int.negSucc 142070,
    Int.negSucc 1662238, Int.negSucc 950419, Int.ofNat 763418, Int.ofNat 1221799, Int.ofNat 574105, Int.negSucc 93152, Int.negSucc 387093, Int.negSucc 317340,
    Int.negSucc 137639, Int.negSucc 28267, Int.ofNat 14565, Int.ofNat 17558, Int.ofNat 10304, Int.ofNat 4532, Int.ofNat 1610, Int.ofNat 459
],
  [
    Int.negSucc 6276095455421, Int.ofNat 11429220850549, Int.negSucc 8314708109019, Int.ofNat 3911839877657, Int.ofNat 798342015489, Int.negSucc 4806646397619, Int.ofNat 7342524643263, Int.negSucc 8075133823789,
    Int.ofNat 7174762083220, Int.negSucc 5208125280685, Int.ofNat 2909601833059, Int.negSucc 924188934911, Int.negSucc 374492977527, Int.ofNat 931072148634, Int.negSucc 928446827192, Int.ofNat 643755043064,
    Int.negSucc 317022900090, Int.ofNat 82698283717, Int.ofNat 29680912155, Int.negSucc 53256186716, Int.ofNat 36397758081, Int.negSucc 13691111442, Int.negSucc 617586565, Int.ofNat 5816313485,
    Int.negSucc 5746518908, Int.ofNat 3695318480, Int.negSucc 1370024858, Int.negSucc 432782840, Int.ofNat 1317952019, Int.negSucc 1266078790, Int.ofNat 645612733, Int.ofNat 20239423,
    Int.negSucc 374139344, Int.ofNat 369559657, Int.negSucc 174673508, Int.negSucc 18144573, Int.ofNat 109620716, Int.negSucc 101953421, Int.ofNat 43291735, Int.ofNat 15581798,
    Int.negSucc 43399155, Int.ofNat 34919316, Int.negSucc 4553341, Int.negSucc 20356319, Int.ofNat 22417490, Int.negSucc 5153786, Int.negSucc 14225925, Int.ofNat 14883116,
    Int.negSucc 258483, Int.negSucc 12324054, Int.ofNat 10181453, Int.ofNat 8819833, Int.negSucc 10992280, Int.negSucc 6787570, Int.ofNat 5932991, Int.ofNat 3838746,
    Int.negSucc 1674829, Int.negSucc 858495, Int.ofNat 403123, Int.negSucc 712081, Int.negSucc 768495, Int.ofNat 989005, Int.ofNat 1447087, Int.negSucc 482767,
    Int.negSucc 1801772, Int.negSucc 630420, Int.ofNat 984536, Int.ofNat 1152173, Int.ofNat 454271, Int.negSucc 176697, Int.negSucc 412800, Int.negSucc 286173,
    Int.negSucc 111137, Int.negSucc 17013, Int.ofNat 19542, Int.ofNat 16284, Int.ofNat 9256, Int.ofNat 3869, Int.ofNat 1207, Int.ofNat 393
],
  [
    Int.negSucc 9974694735638, Int.ofNat 19929374628806, Int.negSucc 19577941988686, Int.ofNat 18224519582706, Int.negSucc 15301197540838, Int.ofNat 10799428818563, Int.negSucc 5417601507387, Int.ofNat 310099471603,
    Int.ofNat 3412309059407, Int.negSucc 5147666733259, Int.ofNat 4994638225279, Int.negSucc 3607545439766, Int.ofNat 1837571660626, Int.negSucc 370776066456, Int.negSucc 469494097683, Int.ofNat 710617346703,
    Int.negSucc 579135850567, Int.ofNat 325776676857, Int.negSucc 114834722733, Int.ofNat 1538229936, Int.ofNat 31621489138, Int.negSucc 25110952664, Int.ofNat 10041652579, Int.ofNat 242985984,
    Int.negSucc 4330561761, Int.ofNat 4663158424, Int.negSucc 3292560308, Int.ofNat 1326598623, Int.ofNat 453748892, Int.negSucc 1416291756, Int.ofNat 1356542779, Int.negSucc 622686903,
    Int.negSucc 164982581, Int.ofNat 548078734, Int.negSucc 459162787, Int.ofNat 133785556, Int.ofNat 137646205, Int.negSucc 209614323, Int.ofNat 115905850, Int.ofNat 16806719,
    Int.negSucc 84196287, Int.ofNat 65585263, Int.negSucc 5298886, Int.negSucc 36832387, Int.ofNat 35060253, Int.negSucc 5505349, Int.negSucc 21130550, Int.ofNat 20710530,
    Int.negSucc 813866, Int.negSucc 15483792, Int.ofNat 14197436, Int.ofNat 7807517, Int.negSucc 15183593, Int.negSucc 4092155, Int.ofNat 8580293, Int.ofNat 1647992,
    Int.negSucc 2480962, Int.ofNat 316206, Int.ofNat 66775, Int.negSucc 1212248, Int.negSucc 131389, Int.ofNat 1229040, Int.ofNat 999585, Int.negSucc 714307,
    Int.negSucc 1724454, Int.negSucc 412634, Int.ofNat 1197307, Int.ofNat 1105242, Int.ofNat 271808, Int.negSucc 245650, Int.negSucc 411717, Int.negSucc 265152,
    Int.negSucc 77384, Int.negSucc 7312, Int.ofNat 21213, Int.ofNat 16637, Int.ofNat 6908, Int.ofNat 3801, Int.ofNat 622, Int.ofNat 415
]
]

private def st_LHA_ccc3_p2 : List (List Int) := [
  [
    Int.negSucc 2572075603012, Int.ofNat 6151346830623, Int.negSucc 8770239115266, Int.ofNat 11950209838545, Int.negSucc 14401117605699, Int.ofNat 15086627494844, Int.negSucc 13602889903211, Int.ofNat 10293946290871,
    Int.negSucc 6070609287860, Int.ofNat 2027993604024, Int.ofNat 962180001142, Int.negSucc 2513318571879, Int.ofNat 2753273330673, Int.negSucc 2151114057252, Int.ofNat 1256887358849, Int.negSucc 485091498641,
    Int.ofNat 21111330245, Int.ofNat 148349585830, Int.negSucc 137652714512, Int.ofNat 66340837360, Int.negSucc 7177088322, Int.negSucc 18362817081, Int.ofNat 18702689119, Int.negSucc 9223185869,
    Int.ofNat 246275956, Int.ofNat 4517876543, Int.negSucc 5180735624, Int.ofNat 3236194837, Int.negSucc 491895137, Int.negSucc 1476406541, Int.ofNat 1894346401, Int.negSucc 1053017073,
    Int.negSucc 88243977, Int.ofNat 690367326, Int.negSucc 571282358, Int.ofNat 115338584, Int.ofNat 206518068, Int.negSucc 220397149, Int.ofNat 61590431, Int.ofNat 63017849,
    Int.negSucc 71293867, Int.ofNat 16901006, Int.ofNat 21552507, Int.negSucc 19567209, Int.ofNat 2175145, Int.ofNat 5862096, Int.negSucc 5391768, Int.ofNat 1762029,
    Int.ofNat 680809, Int.negSucc 3036579, Int.ofNat 6286277, Int.ofNat 3892843, Int.negSucc 9729741, Int.negSucc 5427515, Int.ofNat 7716321, Int.ofNat 4385644,
    Int.negSucc 4248567, Int.negSucc 1406787, Int.ofNat 2151901, Int.negSucc 1064275, Int.negSucc 1366082, Int.ofNat 2070217, Int.ofNat 1274811, Int.negSucc 1763237,
    Int.negSucc 1535950, Int.ofNat 280271, Int.ofNat 1073577, Int.ofNat 993592, Int.ofNat 244122, Int.negSucc 414700, Int.negSucc 383134, Int.negSucc 205191,
    Int.negSucc 78528, Int.ofNat 17113, Int.ofNat 19161, Int.ofNat 13656, Int.ofNat 7865, Int.ofNat 1663, Int.ofNat 1106, Int.ofNat 41
],
  [
    Int.ofNat 6207290666351, Int.negSucc 12105665574281, Int.ofNat 11021429520426, Int.negSucc 8844397139981, Int.ofNat 5449818693533, Int.negSucc 1198042694937, Int.negSucc 3057419942068, Int.ofNat 6282088152177,
    Int.negSucc 7718493827785, Int.ofNat 7223870489385, Int.negSucc 5302011456987, Int.ofNat 2832126094136, Int.negSucc 665632964406, Int.negSucc 690678228699, Int.ofNat 1170304094821, Int.negSucc 1029244882012,
    Int.ofNat 629089168997, Int.negSucc 253055038516, Int.ofNat 28817974494, Int.ofNat 47346443044, Int.negSucc 39506147249, Int.ofNat 9682462576, Int.ofNat 9690793164, Int.negSucc 13110175164,
    Int.ofNat 7504435123, Int.negSucc 564700907, Int.negSucc 3645732395, Int.ofNat 4366413774, Int.negSucc 2641171242, Int.ofNat 177386802, Int.ofNat 1495423141, Int.negSucc 1696742449,
    Int.ofNat 791251629, Int.ofNat 270834849, Int.negSucc 733273677, Int.ofNat 502478856, Int.negSucc 9827025, Int.negSucc 280115023, Int.ofNat 232249536, Int.negSucc 24565831,
    Int.negSucc 110962643, Int.ofNat 96290815, Int.negSucc 7568364, Int.negSucc 48676237, Int.ofNat 39026518, Int.negSucc 441791, Int.negSucc 24197884, Int.ofNat 18305071,
    Int.ofNat 1759675, Int.negSucc 13643211, Int.ofNat 13343288, Int.ofNat 4702431, Int.negSucc 17275981, Int.negSucc 580548, Int.ofNat 12170051, Int.negSucc 1074327,
    Int.negSucc 5147348, Int.ofNat 2190037, Int.ofNat 841391, Int.negSucc 2584191, Int.ofNat 477591, Int.ofNat 2297267, Int.negSucc 49228, Int.negSucc 1617155,
    Int.negSucc 1074763, Int.ofNat 261437, Int.ofNat 1277588, Int.ofNat 942045, Int.negSucc 37900, Int.negSucc 422262, Int.negSucc 349869, Int.negSucc 191519,
    Int.negSucc 38043, Int.ofNat 20215, Int.ofNat 18786, Int.ofNat 13313, Int.ofNat 5787, Int.ofNat 1381, Int.ofNat 844, Int.negSucc 32
],
  [
    Int.ofNat 4208373601332, Int.negSucc 8718550060001, Int.ofNat 9417223811671, Int.negSucc 9992636149165, Int.ofNat 9863045022736, Int.negSucc 8667394993044, Int.ofNat 6444128352338, Int.negSucc 3625620092731,
    Int.ofNat 858510382634, Int.ofNat 1257506213160, Int.negSucc 2388064914964, Int.ofNat 2547297513076, Int.negSucc 2027937739064, Int.ofNat 1234726618996, Int.negSucc 512837290979, Int.ofNat 46632209921,
    Int.ofNat 146445899195, Int.negSucc 153247787568, Int.ofNat 84441548715, Int.negSucc 18675102421, Int.negSucc 13501705744, Int.ofNat 16285211708, Int.negSucc 6329912819, Int.negSucc 2992069328,
    Int.ofNat 6481150960, Int.negSucc 4922165767, Int.ofNat 1270962356, Int.ofNat 1836452635, Int.negSucc 3013940224, Int.ofNat 2223219427, Int.negSucc 438064767, Int.negSucc 1049372591,
    Int.ofNat 1426508768, Int.negSucc 778960085, Int.negSucc 156537424, Int.ofNat 652627245, Int.negSucc 509283810, Int.ofNat 51624056, Int.ofNat 269461593, Int.negSucc 259634431,
    Int.ofNat 50539045, Int.ofNat 117112277, Int.negSucc 122706583, Int.ofNat 22874576, Int.ofNat 57971524, Int.negSucc 58013562, Int.ofNat 5205114, Int.ofNat 34134059,
    Int.negSucc 27930394, Int.negSucc 3088968, Int.ofNat 25707138, Int.negSucc 11969831, Int.negSucc 16291351, Int.ofNat 10806179, Int.ofNat 6537326, Int.negSucc 5021882,
    Int.negSucc 192740, Int.ofNat 1451880, Int.negSucc 1859881, Int.negSucc 519602, Int.ofNat 1338539, Int.ofNat 850776, Int.negSucc 36095, Int.negSucc 1293329,
    Int.negSucc 1312319, Int.ofNat 653517, Int.ofNat 1543066, Int.ofNat 583830, Int.negSucc 190173, Int.negSucc 386107, Int.negSucc 365175, Int.negSucc 142618,
    Int.negSucc 4123, Int.ofNat 14048, Int.ofNat 22943, Int.ofNat 10997, Int.ofNat 3468, Int.ofNat 1950, Int.ofNat 68, Int.ofNat 190
],
  [
    Int.ofNat 951185024287, Int.negSucc 2206086589759, Int.ofNat 2991948363203, Int.negSucc 3934201945556, Int.ofNat 4635938526443, Int.negSucc 4783574852555, Int.ofNat 4262806580144, Int.negSucc 3190405950012,
    Int.ofNat 1853981615477, Int.negSucc 591788901432, Int.negSucc 331963717400, Int.ofNat 804596480916, Int.negSucc 870838439726, Int.ofNat 678033005387, Int.negSucc 396449813491, Int.ofNat 153860646459,
    Int.negSucc 7552137877, Int.negSucc 46359098544, Int.ofNat 43321529300, Int.negSucc 20970395069, Int.ofNat 2686826696, Int.ofNat 4448451771, Int.negSucc 3372882960, Int.negSucc 334099521,
    Int.ofNat 2823706758, Int.negSucc 2955427727, Int.ofNat 1430057802, Int.ofNat 434362743, Int.negSucc 1571117057, Int.ofNat 1586197006, Int.negSucc 773854314, Int.negSucc 195876533,
    Int.ofNat 731001461, Int.negSucc 654727894, Int.ofNat 211554797, Int.ofNat 196384460, Int.negSucc 318307964, Int.ofNat 179593565, Int.ofNat 26894357, Int.negSucc 129389573,
    Int.ofNat 95065129, Int.negSucc 3528053, Int.negSucc 53356242, Int.ofNat 44729546, Int.negSucc 2501313, Int.negSucc 26263452, Int.ofNat 20423283, Int.ofNat 2918203,
    Int.negSucc 15900891, Int.ofNat 9593137, Int.ofNat 9917326, Int.negSucc 12154150, Int.negSucc 7985194, Int.ofNat 7600131, Int.ofNat 5727670, Int.negSucc 2894491,
    Int.negSucc 2521955, Int.ofNat 1132724, Int.ofNat 154778, Int.negSucc 1236439, Int.ofNat 758964, Int.ofNat 1726595, Int.negSucc 526052, Int.negSucc 1956245,
    Int.negSucc 610601, Int.ofNat 1083002, Int.ofNat 1280922, Int.ofNat 444464, Int.negSucc 288264, Int.negSucc 455170, Int.negSucc 296515, Int.negSucc 98395,
    Int.ofNat 3793, Int.ofNat 23694, Int.ofNat 19376, Int.ofNat 8587, Int.ofNat 3223, Int.ofNat 1002, Int.ofNat 193, Int.ofNat 65
],
  [
    Int.negSucc 403346588444, Int.ofNat 527584455161, Int.ofNat 307439588756, Int.negSucc 1644027934006, Int.ofNat 3281417899541, Int.negSucc 4835158040394, Int.ofNat 5829100286446, Int.negSucc 5891948941818,
    Int.ofNat 4946374483392, Int.negSucc 3269004022151, Int.ofNat 1376014253023, Int.ofNat 203334880129, Int.negSucc 1139120790211, Int.ofNat 1392121732334, Int.negSucc 1158285425784, Int.ofNat 724142189762,
    Int.negSucc 325449046293, Int.ofNat 75729365898, Int.ofNat 24701656375, Int.negSucc 33803623380, Int.ofNat 12460228008, Int.ofNat 4157851026, Int.negSucc 7464660674, Int.ofNat 2813721304,
    Int.ofNat 2510989572, Int.negSucc 4716070903, Int.ofNat 3621353449, Int.negSucc 893424471, Int.negSucc 1531702868, Int.ofNat 2420337429, Int.negSucc 1679555111, Int.ofNat 186402749,
    Int.ofNat 923282395, Int.negSucc 1052257413, Int.ofNat 430778407, Int.ofNat 253768064, Int.negSucc 486952550, Int.ofNat 263394576, Int.ofNat 72707740, Int.negSucc 212633344,
    Int.ofNat 120916125, Int.ofNat 35084673, Int.negSucc 97937950, Int.ofNat 49393011, Int.ofNat 24383067, Int.negSucc 48641541, Int.ofNat 18985261, Int.ofNat 19186826,
    Int.negSucc 26379470, Int.ofNat 7039338, Int.ofNat 17876695, Int.negSucc 19048028, Int.negSucc 9162292, Int.ofNat 16183627, Int.ofNat 2600529, Int.negSucc 8156941,
    Int.ofNat 1538125, Int.ofNat 2383660, Int.negSucc 2920010, Int.negSucc 206296, Int.ofNat 2404327, Int.ofNat 302388, Int.negSucc 1168885, Int.negSucc 1224521,
    Int.negSucc 453527, Int.ofNat 1181851, Int.ofNat 1392436, Int.ofNat 124859, Int.negSucc 448835, Int.negSucc 374233, Int.negSucc 273525, Int.negSucc 63792,
    Int.ofNat 31135, Int.ofNat 15731, Int.ofNat 19734, Int.ofNat 7085, Int.ofNat 1200, Int.ofNat 1504, Int.negSucc 320, Int.ofNat 217
],
  [
    Int.negSucc 5328874491782, Int.ofNat 10877039790338, Int.negSucc 11232263679341, Int.ofNat 11004021964828, Int.negSucc 9509329823849, Int.ofNat 6551107995134, Int.negSucc 2602923413426, Int.negSucc 1371204348351,
    Int.ofNat 4351009414571, Int.negSucc 5704033238184, Int.ofNat 5411617555516, Int.negSucc 3990154164310, Int.ofNat 2191213849457, Int.negSucc 662913690782, Int.negSucc 261540126083, Int.ofNat 583076183892,
    Int.negSucc 510274818147, Int.ofNat 291934264014, Int.negSucc 100124826809, Int.negSucc 1878659105, Int.ofNat 27909710918, Int.negSucc 18129361164, Int.ofNat 3707305748, Int.ofNat 3218587623,
    Int.negSucc 3317077104, Int.ofNat 850023647, Int.ofNat 1259434342, Int.negSucc 2011323299, Int.ofNat 1456081801, Int.negSucc 154921015, Int.negSucc 1036781266, Int.ofNat 1382662614,
    Int.negSucc 774184316, Int.negSucc 205178007, Int.ofNat 783815702, Int.negSucc 639662131, Int.ofNat 75468734, Int.ofNat 360290783, Int.negSucc 368477582, Int.ofNat 82811947,
    Int.ofNat 166656555, Int.negSucc 187056566, Int.ofNat 39870808, Int.ofNat 88304514, Int.negSucc 90612693, Int.ofNat 9071770, Int.ofNat 52452231, Int.negSucc 41611974,
    Int.negSucc 6638185, Int.ofNat 34167229, Int.negSucc 13908722, Int.negSucc 18629559, Int.ofNat 11563658, Int.ofNat 5611006, Int.negSucc 3373540, Int.ofNat 1119943,
    Int.negSucc 1201341, Int.negSucc 2060351, Int.ofNat 1735658, Int.ofNat 356606, Int.negSucc 516461, Int.ofNat 1413695, Int.negSucc 617661, Int.negSucc 2431179,
    Int.ofNat 324984, Int.ofNat 1918630, Int.ofNat 687178, Int.negSucc 57593, Int.negSucc 338086, Int.negSucc 496191, Int.negSucc 174890, Int.negSucc 2990,
    Int.ofNat 5688, Int.ofNat 33712, Int.ofNat 12002, Int.ofNat 4247, Int.ofNat 2472, Int.negSucc 51, Int.ofNat 228, Int.negSucc 21
],
  [
    Int.negSucc 2285782444701, Int.ofNat 4984801176288, Int.negSucc 6155290871031, Int.ofNat 7847279075735, Int.negSucc 9620137348209, Int.ofNat 10874001667815, Int.negSucc 11028277574996, Int.ofNat 9773905388712,
    Int.negSucc 7257125936143, Int.ofNat 4066859594689, Int.negSucc 1008039435841, Int.negSucc 1226301214061, Int.ofNat 2311650892916, Int.negSucc 2354192386166, Int.ofNat 1754602482244, Int.negSucc 976302340661,
    Int.ofNat 351079163690, Int.negSucc 3965328774, Int.negSucc 105251288321, Int.ofNat 85924219282, Int.negSucc 34151675225, Int.negSucc 1750931412, Int.ofNat 14013669277, Int.negSucc 12356813396,
    Int.ofNat 6678437536, Int.negSucc 1699748291, Int.negSucc 1309818461, Int.ofNat 2213986743, Int.negSucc 1430722345, Int.ofNat 20296204, Int.ofNat 817500161, Int.negSucc 613161111,
    Int.negSucc 136386582, Int.ofNat 595301425, Int.negSucc 405868451, Int.negSucc 106278136, Int.ofNat 404327245, Int.negSucc 277807377, Int.negSucc 46223936, Int.ofNat 228785323,
    Int.negSucc 156307433, Int.negSucc 25468246, Int.ofNat 119362679, Int.negSucc 72150422, Int.negSucc 22601680, Int.ofNat 59495000, Int.negSucc 25216920, Int.negSucc 19109734,
    Int.ofNat 27360827, Int.negSucc 1574628, Int.negSucc 14137768, Int.ofNat 710977, Int.ofNat 1165479, Int.ofNat 4016534, Int.ofNat 4303356, Int.negSucc 5227546,
    Int.negSucc 3191306, Int.ofNat 4005981, Int.ofNat 18508, Int.negSucc 2398629, Int.ofNat 2162382, Int.ofNat 1405781, Int.negSucc 2676020, Int.negSucc 1447800,
    Int.ofNat 1378141, Int.ofNat 1360835, Int.ofNat 508475, Int.negSucc 71367, Int.negSucc 541005, Int.negSucc 410711, Int.negSucc 79710, Int.negSucc 9507,
    Int.ofNat 22454, Int.ofNat 32644, Int.ofNat 5352, Int.ofNat 4664, Int.ofNat 1603, Int.negSucc 514, Int.ofNat 496, Int.negSucc 203
],
  [
    Int.ofNat 5208799425992, Int.negSucc 10514449550131, Int.ofNat 10553378508857, Int.negSucc 9944533607615, Int.ofNat 8154830999094, Int.negSucc 5094590682787, Int.ofNat 1264790123749, Int.ofNat 2421233401054,
    Int.negSucc 5038224640863, Int.ofNat 6049024198096, Int.negSucc 5498001566838, Int.ofNat 3921906607381, Int.negSucc 2058953371375, Int.ofNat 527752849951, Int.ofNat 368498016067, Int.negSucc 652710315472,
    Int.ofNat 545703894855, Int.negSucc 300930240654, Int.ofNat 90816492830, Int.ofNat 22448799137, Int.negSucc 53503369788, Int.ofNat 42728087771, Int.negSucc 21785378312, Int.ofNat 4688249174,
    Int.ofNat 5792453349, Int.negSucc 10148464763, Int.ofNat 9162799633, Int.negSucc 4553903214, Int.negSucc 662610523, Int.ofNat 3600549349, Int.negSucc 3317235974, Int.ofNat 1112241089,
    Int.ofNat 881228879, Int.negSucc 1409663044, Int.ofNat 704060663, Int.ofNat 205470455, Int.negSucc 547983018, Int.ofNat 301778894, Int.ofNat 83126375, Int.negSucc 230444365,
    Int.ofNat 117695314, Int.ofNat 49459691, Int.negSucc 104336736, Int.ofNat 44895559, Int.ofNat 28661364, Int.negSucc 46885746, Int.ofNat 18819538, Int.ofNat 14832335,
    Int.negSucc 21492709, Int.ofNat 10093593, Int.ofNat 4259689, Int.negSucc 19337287, Int.ofNat 6876099, Int.ofNat 15366327, Int.negSucc 8445589, Int.negSucc 6759885,
    Int.ofNat 6132851, Int.ofNat 433590, Int.negSucc 3776225, Int.ofNat 1905965, Int.ofNat 2409490, Int.negSucc 1553089, Int.negSucc 1896686, Int.negSucc 171902,
    Int.ofNat 972464, Int.ofNat 1353930, Int.ofNat 538132, Int.negSucc 488830, Int.negSucc 540533, Int.negSucc 237502, Int.negSucc 95662, Int.ofNat 22143,
    Int.ofNat 40181, Int.ofNat 12511, Int.ofNat 10467, Int.ofNat 1844, Int.ofNat 480, Int.ofNat 271, Int.negSucc 53, Int.ofNat 20
]
]

private def st_LHA_ccc3_p3 : List (List Int) := [
  [
    Int.ofNat 2474227641958, Int.negSucc 5226997079856, Int.ofNat 5996597091450, Int.negSucc 7050942303866, Int.ofNat 8044517378963, Int.negSucc 8553376356816, Int.ofNat 8213637631421, Int.negSucc 6888362765571,
    Int.ofNat 4767647287700, Int.negSucc 2326492413919, Int.ofNat 144072986567, Int.ofNat 1327136669627, Int.negSucc 1922932288261, Int.ofNat 1783834125989, Int.negSucc 1236859737318, Int.ofNat 623547783916,
    Int.negSucc 168301031773, Int.negSucc 61513949376, Int.ofNat 113780518844, Int.negSucc 77369206776, Int.ofNat 24155914794, Int.ofNat 11690934155, Int.negSucc 25280605954, Int.ofNat 23741436991,
    Int.negSucc 14829400331, Int.ofNat 4032118915, Int.ofNat 4610132944, Int.negSucc 8379347558, Int.ofNat 6901746947, Int.negSucc 2420843417, Int.negSucc 1710586587, Int.ofNat 3253566646,
    Int.negSucc 2227090420, Int.ofNat 252982283, Int.ofNat 1025228572, Int.negSucc 1054847720, Int.ofNat 353377583, Int.ofNat 271396986, Int.negSucc 409420619, Int.ofNat 181629483,
    Int.ofNat 75141379, Int.negSucc 154089725, Int.ofNat 75485148, Int.ofNat 27311478, Int.negSucc 62323031, Int.ofNat 30837525, Int.ofNat 15216832, Int.negSucc 29106256,
    Int.ofNat 13203896, Int.ofNat 11463568, Int.negSucc 20769321, Int.negSucc 2762468, Int.ofNat 14855000, Int.ofNat 1375669, Int.negSucc 6464608, Int.negSucc 1105151,
    Int.ofNat 1869876, Int.ofNat 242668, Int.negSucc 979394, Int.ofNat 655627, Int.ofNat 1542651, Int.negSucc 984069, Int.negSucc 2201772, Int.ofNat 87884,
    Int.ofNat 1680987, Int.ofNat 1066511, Int.ofNat 82018, Int.negSucc 509393, Int.negSucc 515479, Int.negSucc 182572, Int.negSucc 28063, Int.ofNat 26085,
    Int.ofNat 39416, Int.ofNat 9323, Int.ofNat 6856, Int.ofNat 2036, Int.negSucc 686, Int.ofNat 797, Int.negSucc 389, Int.ofNat 170
],
  [
    Int.negSucc 2134095255757, Int.ofNat 4309127332621, Int.negSucc 4286638956382, Int.ofNat 3868022866088, Int.negSucc 2776355623545, Int.ofNat 1017571247352, Int.ofNat 1053766910140, Int.negSucc 2873280927158,
    Int.ofNat 3928375920573, Int.negSucc 3992033642149, Int.ofNat 3204067808508, Int.negSucc 1971573586551, Int.ofNat 761896491079, Int.ofNat 92472036412, Int.negSucc 485526478624, Int.ofNat 507051544601,
    Int.negSucc 337610462494, Int.ofNat 141565899045, Int.negSucc 9053859756, Int.negSucc 44415762364, Int.ofNat 44854642682, Int.negSucc 24772551862, Int.ofNat 4769275198, Int.ofNat 7815010752,
    Int.negSucc 12693470679, Int.ofNat 11530559889, Int.negSucc 6482560973, Int.ofNat 341551169, Int.ofNat 3999666593, Int.negSucc 4930939517, Int.ofNat 2961481528, Int.negSucc 103012690,
    Int.negSucc 1692411056, Int.ofNat 1749602226, Int.negSucc 711482350, Int.negSucc 318834040, Int.ofNat 677409526, Int.negSucc 420597310, Int.negSucc 1536090, Int.ofNat 220890611,
    Int.negSucc 176431691, Int.ofNat 25256232, Int.ofNat 70053819, Int.negSucc 65200495, Int.ofNat 10709315, Int.ofNat 25924754, Int.negSucc 20473958, Int.ofNat 298011,
    Int.ofNat 11965176, Int.negSucc 5617213, Int.negSucc 10998459, Int.ofNat 1759016, Int.ofNat 11542157, Int.ofNat 1247479, Int.negSucc 8854769, Int.negSucc 463236,
    Int.ofNat 4860068, Int.negSucc 1621145, Int.negSucc 1963803, Int.ofNat 2685846, Int.ofNat 827253, Int.negSucc 2414758, Int.negSucc 1230774, Int.ofNat 821293,
    Int.ofNat 1472177, Int.ofNat 944440, Int.negSucc 229941, Int.negSucc 658965, Int.negSucc 357603, Int.negSucc 138327, Int.ofNat 3240, Int.ofNat 49498,
    Int.ofNat 20350, Int.ofNat 12100, Int.ofNat 3680, Int.ofNat 451, Int.ofNat 271, Int.ofNat 51, Int.negSucc 58, Int.ofNat 41
],
  [
    Int.negSucc 1470598768534, Int.ofNat 3053983677344, Int.negSucc 3334795942376, Int.ofNat 3628458532374, Int.negSucc 3732999490459, Int.ofNat 3474955884104, Int.negSucc 2786220741948, Int.ofNat 1748494555530,
    Int.negSucc 577291864390, Int.negSucc 455714897223, Int.ofNat 1129032218097, Int.negSucc 1354513749355, Int.ofNat 1196885533021, Int.negSucc 824715760467, Int.ofNat 424938509386, Int.negSucc 128030222846,
    Int.negSucc 22877160686, Int.ofNat 55868719896, Int.negSucc 29163152130, Int.negSucc 6591828977, Int.ofNat 25861402824, Int.negSucc 25852227879, Int.ofNat 14914768184, Int.negSucc 2311588224,
    Int.negSucc 6346057106, Int.ofNat 9298232480, Int.negSucc 7409823334, Int.ofNat 3013269735, Int.ofNat 1170787013, Int.negSucc 3207374088, Int.ofNat 2762153791, Int.negSucc 959076136,
    Int.negSucc 637275360, Int.ofNat 1127873672, Int.negSucc 659261164, Int.negSucc 32806693, Int.ofNat 357916517, Int.negSucc 246352333, Int.negSucc 6935452, Int.ofNat 125761140,
    Int.negSucc 69842890, Int.negSucc 30377546, Int.ofNat 58482273, Int.negSucc 14771770, Int.negSucc 31785784, Int.ofNat 33024179, Int.ofNat 1739759, Int.negSucc 25499977,
    Int.ofNat 19589275, Int.ofNat 3748236, Int.negSucc 25642144, Int.ofNat 11279846, Int.ofNat 18309692, Int.negSucc 12866844, Int.negSucc 6746853, Int.ofNat 8148210,
    Int.negSucc 877867, Int.negSucc 3580347, Int.ofNat 2868058, Int.ofNat 1318577, Int.negSucc 1591378, Int.negSucc 981050, Int.negSucc 728992, Int.ofNat 588758,
    Int.ofNat 1947380, Int.ofNat 586386, Int.negSucc 749762, Int.negSucc 498297, Int.negSucc 249606, Int.negSucc 131469, Int.ofNat 64782, Int.ofNat 45155,
    Int.ofNat 4968, Int.ofNat 16457, Int.negSucc 367, Int.negSucc 474, Int.ofNat 1430, Int.negSucc 904, Int.ofNat 435, Int.negSucc 167
],
  [
    Int.negSucc 538838094009, Int.ofNat 1085985314206, Int.negSucc 1138651746023, Int.ofNat 1288631352493, Int.negSucc 1548126449420, Int.ofNat 1842079846579, Int.negSucc 2023906685220, Int.ofNat 1950460347779,
    Int.negSucc 1568768733265, Int.ofNat 956769305524, Int.negSucc 290725919771, Int.negSucc 240049338728, Int.ofNat 519142106962, Int.negSucc 542305807422, Int.ofNat 396176215819, Int.negSucc 199165745111,
    Int.ofNat 43438816289, Int.ofNat 33322818880, Int.negSucc 41755640581, Int.ofNat 15402297013, Int.ofNat 14113107509, Int.negSucc 29637483464, Int.ofNat 28587988873, Int.negSucc 16859537122,
    Int.ofNat 2569400899, Int.ofNat 7844266195, Int.negSucc 11351530204, Int.ofNat 8555386134, Int.negSucc 2684412654, Int.negSucc 2408909547, Int.ofNat 4320564149, Int.negSucc 3079178432,
    Int.ofNat 524151005, Int.ofNat 1314803116, Int.negSucc 1548141613, Int.ofNat 652033259, Int.ofNat 310295963, Int.negSucc 634973916, Int.ofNat 345807729, Int.ofNat 85335864,
    Int.negSucc 264712370, Int.ofNat 153024458, Int.ofNat 41809021, Int.negSucc 123524940, Int.ofNat 64067234, Int.ofNat 30456909, Int.negSucc 61141662, Int.ofNat 24957704,
    Int.ofNat 24033947, Int.negSucc 35747825, Int.negSucc 54887, Int.ofNat 23806055, Int.negSucc 4971936, Int.negSucc 7963916, Int.ofNat 2370793, Int.negSucc 513649,
    Int.ofNat 324728, Int.ofNat 1516232, Int.negSucc 1154419, Int.ofNat 514595, Int.ofNat 796794, Int.negSucc 2416749, Int.negSucc 924373, Int.ofNat 2324628,
    Int.ofNat 1425722, Int.negSucc 321119, Int.negSucc 517874, Int.negSucc 465087, Int.negSucc 275502, Int.ofNat 23068, Int.ofNat 57881, Int.ofNat 20270,
    Int.ofNat 18826, Int.ofNat 5373, Int.negSucc 656, Int.ofNat 864, Int.ofNat 50, Int.negSucc 235, Int.ofNat 183, Int.negSucc 93
],
  [
    Int.negSucc 326960394457, Int.ofNat 617210794128, Int.negSucc 572065248386, Int.ofNat 662324477830, Int.negSucc 993367385841, Int.ofNat 1531346416650, Int.negSucc 2090847259925, Int.ofNat 2422897307002,
    Int.negSucc 2348716026664, Int.ofNat 1856571584378, Int.negSucc 1105860252681, Int.ofNat 342417741468, Int.ofNat 219573936257, Int.negSucc 482100502930, Int.ofNat 477047063011, Int.negSucc 317731354547,
    Int.ofNat 128092180647, Int.ofNat 9626492333, Int.negSucc 69853255903, Int.ofNat 68312842546, Int.negSucc 36167257914, Int.ofNat 511545470, Int.ofNat 23212215932, Int.negSucc 30400954163,
    Int.ofNat 23723070459, Int.negSucc 9824651238, Int.negSucc 3646604613, Int.ofNat 10980742277, Int.negSucc 10573404699, Int.ofNat 5005043297, Int.ofNat 1153053694, Int.negSucc 4328856412,
    Int.ofNat 3774818339, Int.negSucc 1199572491, Int.negSucc 1044833901, Int.ofNat 1669789779, Int.negSucc 929891689, Int.negSucc 113533511, Int.ofNat 613120290, Int.negSucc 448117728,
    Int.ofNat 28581922, Int.ofNat 222508755, Int.negSucc 187254199, Int.ofNat 16999889, Int.ofNat 90249377, Int.negSucc 72479759, Int.ofNat 1075426, Int.ofNat 40214354,
    Int.negSucc 26529388, Int.negSucc 10946613, Int.ofNat 15770697, Int.ofNat 3992588, Int.negSucc 987890, Int.negSucc 4532841, Int.negSucc 4087539, Int.ofNat 4862776,
    Int.ofNat 2161498, Int.negSucc 3957131, Int.ofNat 874551, Int.ofNat 2783726, Int.negSucc 2243893, Int.negSucc 2406163, Int.ofNat 1277799, Int.ofNat 2003806,
    Int.ofNat 641903, Int.negSucc 346923, Int.negSucc 632274, Int.negSucc 440349, Int.negSucc 114651, Int.ofNat 59627, Int.ofNat 43861, Int.ofNat 19235,
    Int.ofNat 16015, Int.negSucc 359, Int.ofNat 406, Int.ofNat 804, Int.negSucc 537, Int.ofNat 225, Int.negSucc 57, Int.ofNat 3
],
  [
    Int.ofNat 1178175140889, Int.negSucc 2438754177492, Int.ofNat 2593059914059, Int.negSucc 2593445095315, Int.ofNat 2211777582762, Int.negSucc 1356324538367, Int.ofNat 144239696911, Int.ofNat 1131703321030,
    Int.negSucc 2125550807945, Int.ofNat 2586544179576, Int.negSucc 2458560364594, Int.ofNat 1885147865008, Int.negSucc 1126746223809, Int.ofNat 440742506210, Int.ofNat 13405540265, Int.negSucc 205242195338,
    Int.ofNat 202022466267, Int.negSucc 107253887968, Int.ofNat 7072343984, Int.ofNat 53991897670, Int.negSucc 69121923917, Int.ofNat 52143657899, Int.negSucc 21866286229, Int.negSucc 6255417390,
    Int.ofNat 22780060509, Int.negSucc 24802026925, Int.ofNat 15538893371, Int.negSucc 2267132976, Int.negSucc 7524134028, Int.ofNat 9957855955, Int.negSucc 6148613274, Int.ofNat 389991916,
    Int.ofNat 3264309740, Int.negSucc 3423757649, Int.ofNat 1386106049, Int.ofNat 631409908, Int.negSucc 1308887300, Int.ofNat 778729300, Int.ofNat 40507030, Int.negSucc 427892796,
    Int.ofNat 304276781, Int.negSucc 11716628, Int.negSucc 137092721, Int.ofNat 93802506, Int.ofNat 6787150, Int.negSucc 45532047, Int.ofNat 18083127, Int.ofNat 13920676,
    Int.negSucc 14584976, Int.negSucc 8934465, Int.ofNat 13378956, Int.ofNat 10369319, Int.negSucc 10530249, Int.negSucc 6312486, Int.ofNat 6145631, Int.ofNat 1060735,
    Int.negSucc 2505569, Int.ofNat 1142807, Int.ofNat 899184, Int.negSucc 527478, Int.negSucc 1066693, Int.negSucc 1358044, Int.ofNat 1027231, Int.ofNat 2393608,
    Int.ofNat 206888, Int.negSucc 957875, Int.negSucc 393395, Int.negSucc 307085, Int.negSucc 109373, Int.ofNat 143580, Int.ofNat 15479, Int.ofNat 5655,
    Int.ofNat 24517, Int.negSucc 10221, Int.ofNat 3320, Int.ofNat 598, Int.negSucc 1272, Int.ofNat 865, Int.negSucc 411, Int.ofNat 154
],
  [
    Int.ofNat 1966811492486, Int.negSucc 3928237560570, Int.ofNat 3960866996941, Int.negSucc 4119246689929, Int.ofNat 4405276092270, Int.negSucc 4655932715518, Int.ofNat 4591654361417, Int.negSucc 3976107652078,
    Int.ofNat 2782196218459, Int.negSucc 1247534828213, Int.negSucc 223706563720, Int.ofNat 1253065866895, Int.negSucc 1657252698248, Int.ofNat 1501774825039, Int.negSucc 1025893811467, Int.ofNat 502264392697,
    Int.negSucc 118220962582, Int.negSucc 67640903933, Int.ofNat 96240439868, Int.negSucc 46902184684, Int.negSucc 12992760129, Int.ofNat 48414506654, Int.negSucc 52747399522, Int.ofNat 35005725123,
    Int.negSucc 9177012029, Int.negSucc 12060741552, Int.ofNat 21065907522, Int.negSucc 17228830375, Int.ofNat 6165556367, Int.ofNat 4179992944, Int.negSucc 8381794055, Int.ofNat 6143205545,
    Int.negSucc 1129517140, Int.negSucc 2497563166, Int.ofNat 2956687690, Int.negSucc 1243956147, Int.negSucc 550650108, Int.ofNat 1121352546, Int.negSucc 596313197, Int.negSucc 132020636,
    Int.ofNat 404410355, Int.negSucc 211811921, Int.negSucc 69254221, Int.ofNat 152947080, Int.negSucc 53980675, Int.negSucc 52640922, Int.ofNat 59424591, Int.negSucc 1222524,
    Int.negSucc 39408549, Int.ofNat 18293472, Int.ofNat 19965838, Int.negSucc 12937388, Int.negSucc 4028733, Int.ofNat 2981474, Int.negSucc 3213476, Int.ofNat 3203480,
    Int.ofNat 2610543, Int.negSucc 4405901, Int.ofNat 929899, Int.ofNat 2750077, Int.negSucc 3672685, Int.negSucc 1423877, Int.ofNat 3635312, Int.ofNat 1293838,
    Int.negSucc 1019823, Int.negSucc 358893, Int.negSucc 430500, Int.negSucc 376441, Int.ofNat 154723, Int.ofNat 80002, Int.negSucc 19710, Int.ofNat 38227,
    Int.ofNat 458, Int.negSucc 6243, Int.ofNat 5037, Int.negSucc 1687, Int.negSucc 104, Int.ofNat 504, Int.negSucc 367, Int.ofNat 179
],
  [
    Int.negSucc 425001855930, Int.ofNat 986135149916, Int.negSucc 1226952571067, Int.ofNat 1182434474744, Int.negSucc 506874777770, Int.negSucc 848373452984, Int.ofNat 2554209792244, Int.negSucc 4044763827296,
    Int.ofNat 4794832432911, Int.negSucc 4572012666527, Int.ofNat 3527205415049, Int.negSucc 2090266821365, Int.ofNat 748796170677, Int.ofNat 160298635840, Int.negSucc 546301481346, Int.ofNat 527060697342,
    Int.negSucc 311896909632, Int.ofNat 84970124432, Int.ofNat 55835292423, Int.negSucc 96988755643, Int.ofNat 72079290809, Int.negSucc 23517183881, Int.negSucc 18395089864, Int.ofNat 39494398572,
    Int.negSucc 38236339430, Int.ofNat 21428624062, Int.negSucc 270976102, Int.negSucc 14439412066, Int.ofNat 17205893450, Int.negSucc 9951743327, Int.negSucc 305186279, Int.ofNat 6668579608,
    Int.negSucc 6609795224, Int.ofNat 2424360101, Int.ofNat 1661277050, Int.negSucc 2954168044, Int.ofNat 1655911736, Int.ofNat 276228861, Int.negSucc 1170513231, Int.ofNat 785288544,
    Int.ofNat 44652800, Int.negSucc 476219134, Int.ofNat 325225637, Int.ofNat 36810818, Int.negSucc 208162344, Int.ofNat 121646253, Int.ofNat 35990424, Int.negSucc 96425649,
    Int.ofNat 37032422, Int.ofNat 31963036, Int.negSucc 31732757, Int.ofNat 9812198, Int.ofNat 6606188, Int.negSucc 19392134, Int.ofNat 9561015, Int.ofNat 11283636,
    Int.negSucc 12932352, Int.negSucc 950724, Int.ofNat 9402666, Int.negSucc 4539397, Int.negSucc 5276835, Int.ofNat 4304934, Int.ofNat 2521939, Int.negSucc 1091972,
    Int.ofNat 17235, Int.negSucc 344825, Int.negSucc 903168, Int.ofNat 113483, Int.ofNat 221008, Int.negSucc 99099, Int.ofNat 68227, Int.ofNat 25117,
    Int.negSucc 28748, Int.ofNat 16296, Int.negSucc 4213, Int.negSucc 715, Int.ofNat 1370, Int.negSucc 817, Int.ofNat 329, Int.negSucc 99
]
]

private def st_LHA_ccc3_p4 : List (List Int) := [
  [
    Int.negSucc 2372589167053, Int.ofNat 4787686746802, Int.negSucc 4906639984676, Int.ofNat 5052133405702, Int.negSucc 5092320955377, Int.ofNat 4821402534042, Int.negSucc 4049076284157, Int.ofNat 2731563933359,
    Int.negSucc 1053588070528, Int.negSucc 610920633057, Int.ofNat 1853287425430, Int.negSucc 2413951630668, Int.ofNat 2288670603498, Int.negSucc 1701640771346, Int.ofNat 974085329246, Int.negSucc 373690121984,
    Int.ofNat 25603087615, Int.ofNat 86355676482, Int.negSucc 56604798731, Int.negSucc 14597305049, Int.ofNat 64164382358, Int.negSucc 72535904059, Int.ofNat 48673354635, Int.negSucc 12144184263,
    Int.negSucc 18679304806, Int.ofNat 32539258012, Int.negSucc 27672386161, Int.ofNat 11073855715, Int.ofNat 5949078605, Int.negSucc 14314359638, Int.ofNat 11905378801, Int.negSucc 3450545925,
    Int.negSucc 3989770127, Int.ofNat 6128881692, Int.negSucc 3487938469, Int.negSucc 406305955, Int.ofNat 2425716361, Int.negSucc 1898821851, Int.ofNat 228211462, Int.ofNat 888055679,
    Int.negSucc 846498746, Int.ofNat 168958482, Int.ofNat 343076230, Int.negSucc 348204489, Int.ofNat 65635168, Int.ofNat 143233153, Int.negSucc 139433491, Int.ofNat 15691185,
    Int.ofNat 62971945, Int.negSucc 47533982, Int.ofNat 8212524, Int.ofNat 22092932, Int.negSucc 29639434, Int.ofNat 2900099, Int.ofNat 20576949, Int.negSucc 12115480,
    Int.negSucc 6661988, Int.ofNat 10802879, Int.negSucc 946894, Int.negSucc 6864637, Int.ofNat 1758669, Int.ofNat 3247326, Int.ofNat 128521, Int.ofNat 44266,
    Int.negSucc 231761, Int.negSucc 997510, Int.negSucc 310783, Int.ofNat 291415, Int.ofNat 12143, Int.negSucc 25207, Int.ofNat 77160, Int.negSucc 17711,
    Int.negSucc 9562, Int.ofNat 13688, Int.negSucc 7117, Int.ofNat 1415, Int.ofNat 815, Int.negSucc 981, Int.ofNat 583, Int.negSucc 255
],
  [
    Int.negSucc 621399216615, Int.ofNat 1090621976482, Int.negSucc 815951212702, Int.ofNat 831613860583, Int.negSucc 1473814220950, Int.ofNat 2728962155697, Int.negSucc 4179980595050, Int.ofNat 5209638505997,
    Int.negSucc 5331683342511, Int.ofNat 4445710211053, Int.negSucc 2871746778773, Int.ofNat 1164563043194, Int.ofNat 164388377373, Int.negSucc 856091080279, Int.ofNat 949791224144, Int.negSucc 680193826583,
    Int.ofNat 317018513698, Int.negSucc 43424275576, Int.negSucc 80828462705, Int.ofNat 86118984114, Int.negSucc 35395920153, Int.negSucc 18668179188, Int.ofNat 49033352109, Int.negSucc 50641662174,
    Int.ofNat 31354124327, Int.negSucc 4532857507, Int.negSucc 16566263767, Int.ofNat 23762321248, Int.negSucc 17056750334, Int.ofNat 3602906361, Int.ofNat 7374240071, Int.negSucc 10383700522,
    Int.ofNat 6194854960, Int.ofNat 212628467, Int.negSucc 4024117876, Int.ofNat 3721921373, Int.negSucc 1065290450, Int.negSucc 1218492593, Int.ofNat 1686496000, Int.negSucc 747157229,
    Int.negSucc 329033040, Int.ofNat 685000255, Int.negSucc 361352097, Int.negSucc 95265042, Int.ofNat 269427750, Int.negSucc 149105979, Int.negSucc 37601636, Int.ofNat 105083017,
    Int.negSucc 56218911, Int.negSucc 11581930, Int.ofNat 46924600, Int.negSucc 30159818, Int.negSucc 15613886, Int.ofNat 27388185, Int.negSucc 2824804, Int.negSucc 13242366,
    Int.ofNat 7351466, Int.ofNat 4106551, Int.negSucc 5912804, Int.negSucc 1496093, Int.ofNat 2779584, Int.ofNat 1214986, Int.ofNat 420743, Int.ofNat 211464,
    Int.negSucc 1066121, Int.negSucc 845961, Int.ofNat 306326, Int.ofNat 109184, Int.negSucc 96618, Int.ofNat 126792, Int.negSucc 9443, Int.negSucc 25044,
    Int.ofNat 23140, Int.negSucc 10140, Int.ofNat 2027, Int.ofNat 386, Int.negSucc 407, Int.ofNat 86, Int.ofNat 50, Int.negSucc 56
],
  [
    Int.ofNat 1805296542981, Int.negSucc 3697670097211, Int.ofNat 3894885155078, Int.negSucc 4028415051709, Int.ofNat 3871615469571, Int.negSucc 3237496318496, Int.ofNat 2080027099228, Int.negSucc 554036631260,
    Int.negSucc 1012306448332, Int.ofNat 2236530893219, Int.negSucc 2839981169101, Int.ofNat 2762233158119, Int.negSucc 2170564306365, Int.ofNat 1364444752555, Int.negSucc 634402823017, Int.ofNat 152866945700,
    Int.ofNat 55837842637, Int.negSucc 72012817447, Int.ofNat 6957593207, Int.ofNat 54846736982, Int.negSucc 76520022951, Int.ofNat 59311999706, Int.negSucc 22342194009, Int.negSucc 13588176058,
    Int.ofNat 34230263123, Int.negSucc 34751291798, Int.ofNat 19626866479, Int.ofNat 442396151, Int.negSucc 14322569822, Int.ofNat 16378865625, Int.negSucc 8801754243, Int.negSucc 1183441383,
    Int.ofNat 6874963710, Int.negSucc 6231310048, Int.ofNat 1905895949, Int.ofNat 1925065407, Int.negSucc 2889424925, Int.ofNat 1466738066, Int.ofNat 371962955, Int.negSucc 1133797378,
    Int.ofNat 719088532, Int.ofNat 45805986, Int.negSucc 421174478, Int.ofNat 293414130, Int.ofNat 7597767, Int.negSucc 158317228, Int.ofNat 103743876, Int.ofNat 9047480,
    Int.negSucc 57336521, Int.ofNat 39285964, Int.ofNat 7719145, Int.negSucc 35279832, Int.ofNat 9543949, Int.ofNat 19757992, Int.negSucc 11079000, Int.negSucc 8104685,
    Int.ofNat 9283092, Int.ofNat 1606653, Int.negSucc 7186936, Int.ofNat 459397, Int.ofNat 4013204, Int.ofNat 90128, Int.ofNat 50934, Int.ofNat 107036,
    Int.negSucc 1470221, Int.negSucc 358257, Int.ofNat 562465, Int.negSucc 126588, Int.negSucc 27162, Int.ofNat 149930, Int.negSucc 70135, Int.negSucc 405,
    Int.ofNat 25021, Int.negSucc 18794, Int.ofNat 6890, Int.negSucc 150, Int.negSucc 1616, Int.ofNat 1285, Int.negSucc 654, Int.ofNat 257
],
  [
    Int.ofNat 1219438670690, Int.negSucc 2296834985792, Int.ofNat 2029028669663, Int.negSucc 1988821443504, Int.ofNat 2446756367972, Int.negSucc 3354878371892, Int.ofNat 4321660930972, Int.negSucc 4819029190689,
    Int.ofNat 4485757298991, Int.negSucc 3333233345291, Int.ofNat 1733049976255, Int.negSucc 211076713354, Int.negSucc 813671229953, Int.ofNat 1194255458503, Int.negSucc 1055279585929, Int.ofNat 664246097601,
    Int.negSucc 274269649281, Int.ofNat 25953715078, Int.ofNat 62820709839, Int.negSucc 47504011307, Int.negSucc 2840830716, Int.ofNat 41717203554, Int.negSucc 52310688056, Int.ofNat 38350436491,
    Int.negSucc 12583704558, Int.negSucc 11231633949, Int.ofNat 23340786200, Int.negSucc 21066114843, Int.ofNat 9107449091, Int.ofNat 3811240233, Int.negSucc 10409785766, Int.ofNat 8846639260,
    Int.negSucc 2658219841, Int.negSucc 2815380757, Int.ofNat 4386512099, Int.negSucc 2486836405, Int.negSucc 278659841, Int.ofNat 1675958520, Int.negSucc 1286247479, Int.ofNat 139625763,
    Int.ofNat 594141444, Int.negSucc 540616116, Int.ofNat 89694203, Int.ofNat 225196031, Int.negSucc 209803477, Int.ofNat 23473642, Int.ofNat 98137343, Int.negSucc 77096031,
    Int.negSucc 1252676, Int.ofNat 49852952, Int.negSucc 35551165, Int.negSucc 19687125, Int.ofNat 34211319, Int.negSucc 162817, Int.negSucc 20854918, Int.ofNat 9119949,
    Int.ofNat 8220850, Int.negSucc 9529500, Int.negSucc 1403958, Int.ofNat 4803274, Int.negSucc 522315, Int.ofNat 640309, Int.ofNat 1350629, Int.negSucc 2017259,
    Int.negSucc 1001725, Int.ofNat 772826, Int.negSucc 88103, Int.negSucc 111236, Int.ofNat 218545, Int.negSucc 61636, Int.negSucc 21863, Int.ofNat 33129,
    Int.negSucc 15925, Int.ofNat 2631, Int.ofNat 1217, Int.negSucc 725, Int.negSucc 151, Int.ofNat 412, Int.negSucc 311, Int.ofNat 159
],
  [
    Int.negSucc 1061767998501, Int.ofNat 2216319350966, Int.negSucc 2416029282602, Int.ofNat 2522345817413, Int.negSucc 2307232897303, Int.ofNat 1630847202600, Int.negSucc 528432704393, Int.negSucc 777274070868,
    Int.ofNat 1952875108709, Int.negSucc 2689584617171, Int.ofNat 2831546879583, Int.negSucc 2432185597146, Int.ofNat 1712556792363, Int.negSucc 949895035050, Int.ofNat 359758619999, Int.negSucc 30169483989,
    Int.negSucc 71751011400, Int.ofNat 42959228213, Int.ofNat 19809417161, Int.negSucc 58459043816, Int.ofNat 58160064598, Int.negSucc 31151911910, Int.negSucc 2419576829, Int.ofNat 26501255592,
    Int.negSucc 33486763348, Int.ofNat 24363616068, Int.negSucc 6701570276, Int.negSucc 9321764228, Int.ofNat 16095442186, Int.negSucc 12345668049, Int.ofNat 2969994688, Int.ofNat 4983881526,
    Int.negSucc 7173834596, Int.ofNat 4116329441, Int.ofNat 421831550, Int.negSucc 2903709395, Int.ofNat 2405882352, Int.negSucc 420507407, Int.negSucc 1034706753, Int.ofNat 1098007060,
    Int.negSucc 292741185, Int.negSucc 394415216, Int.ofNat 463630738, Int.negSucc 116766360, Int.negSucc 182005215, Int.ofNat 195595285, Int.negSucc 27524385, Int.negSucc 96686108,
    Int.ofNat 87236468, Int.ofNat 2288542, Int.negSucc 66343722, Int.ofNat 34856644, Int.ofNat 24847768, Int.negSucc 32215356, Int.ofNat 3039561, Int.ofNat 16149057,
    Int.negSucc 11116967, Int.negSucc 3483070, Int.ofNat 6783384, Int.negSucc 2148429, Int.negSucc 178654, Int.ofNat 3859903, Int.negSucc 1761442, Int.negSucc 2540345,
    Int.ofNat 938534, Int.ofNat 356432, Int.negSucc 492842, Int.ofNat 286547, Int.ofNat 110174, Int.negSucc 165776, Int.ofNat 71865, Int.ofNat 8853,
    Int.negSucc 30649, Int.ofNat 20091, Int.negSucc 6458, Int.negSucc 291, Int.ofNat 1728, Int.negSucc 1233, Int.ofNat 585, Int.negSucc 217
],
  [
    Int.negSucc 1223434426619, Int.ofNat 2333972930512, Int.negSucc 2112450033223, Int.ofNat 2041579302482, Int.negSucc 2313675263390, Int.ofNat 2881182668736, Int.negSucc 3447143600327, Int.ofNat 3629866737821,
    Int.negSucc 3192015054223, Int.ofNat 2184394285837, Int.negSucc 918319268718, Int.negSucc 204481572952, Int.ofNat 890959756245, Int.negSucc 1069662403458, Int.ofNat 871947908755, Int.negSucc 520490155942,
    Int.ofNat 206821507114, Int.negSucc 23698001056, Int.negSucc 32040758581, Int.ofNat 13985374306, Int.ofNat 21726879313, Int.negSucc 42031695783, Int.ofNat 38988294607, Int.negSucc 19996229255,
    Int.negSucc 2565643744, Int.ofNat 18086964045, Int.negSucc 21303550946, Int.ofNat 13526817448, Int.negSucc 1202521944, Int.negSucc 8085566219, Int.ofNat 10021116026, Int.negSucc 5574514542,
    Int.negSucc 666420244, Int.ofNat 4266925705, Int.negSucc 3806406891, Int.ofNat 1012822973, Int.ofNat 1374613373, Int.negSucc 1847480812, Int.ofNat 796071843, Int.ofNat 412640138,
    Int.negSucc 807479890, Int.ofNat 412388459, Int.ofNat 149933562, Int.negSucc 360254565, Int.ofNat 181957584, Int.ofNat 77181447, Int.negSucc 164756029, Int.ofNat 77914883,
    Int.ofNat 51011131, Int.negSucc 88427629, Int.ofNat 16745728, Int.ofNat 41547977, Int.negSucc 28087472, Int.negSucc 2860968, Int.ofNat 14160669, Int.negSucc 9917780,
    Int.negSucc 640009, Int.ofNat 6175672, Int.negSucc 5243666, Int.ofNat 160789, Int.ofNat 6059069, Int.negSucc 1552510, Int.negSucc 3394672, Int.ofNat 757785,
    Int.ofNat 497247, Int.negSucc 570194, Int.ofNat 277014, Int.ofNat 199341, Int.negSucc 188820, Int.ofNat 48490, Int.ofNat 31587, Int.negSucc 34847,
    Int.ofNat 13666, Int.negSucc 351, Int.negSucc 2378, Int.ofNat 1113, Int.ofNat 56, Int.negSucc 385, Int.ofNat 295, Int.negSucc 148
],
  [
    Int.ofNat 536836814398, Int.negSucc 1142884056863, Int.ofNat 1288789778138, Int.negSucc 1357112098462, Int.ofNat 1180145024241, Int.negSucc 668521767163, Int.negSucc 128620885760, Int.ofNat 1027449805442,
    Int.negSucc 1779871594808, Int.ofNat 2178275614976, Int.negSucc 2142459336050, Int.ofNat 1745169778953, Int.negSucc 1166587431496, Int.ofNat 606712083437, Int.negSucc 204130958305, Int.negSucc 520846511,
    Int.ofNat 48841013552, Int.negSucc 18117197903, Int.negSucc 24010818761, Int.ofNat 42511053575, Int.negSucc 33418935180, Int.ofNat 9541539310, Int.ofNat 13721993858, Int.negSucc 26173828517,
    Int.ofNat 24841701111, Int.negSucc 13094620236, Int.negSucc 1786125654, Int.ofNat 12123303874, Int.negSucc 13668224114, Int.ofNat 7567074123, Int.ofNat 938821243, Int.negSucc 6280134698,
    Int.ofNat 6145130147, Int.negSucc 2257380007, Int.negSucc 1702492607, Int.ofNat 3096118925, Int.negSucc 1875853915, Int.negSucc 181952753, Int.ofNat 1303305022, Int.negSucc 1018752392,
    Int.ofNat 87185653, Int.ofNat 534967509, Int.negSucc 484607082, Int.ofNat 59585021, Int.ofNat 237918774, Int.negSucc 213767431, Int.ofNat 22835556, Int.ofNat 115866627,
    Int.negSucc 96578489, Int.negSucc 12123152, Int.ofNat 57211876, Int.negSucc 21049484, Int.negSucc 8980825, Int.ofNat 12901871, Int.negSucc 9934291, Int.ofNat 948868,
    Int.ofNat 7858882, Int.negSucc 7524421, Int.negSucc 1895718, Int.ofNat 7967241, Int.ofNat 274528, Int.negSucc 4409698, Int.negSucc 24976, Int.ofNat 1010322,
    Int.negSucc 685275, Int.ofNat 27421, Int.ofNat 498589, Int.negSucc 223485, Int.negSucc 69058, Int.ofNat 136276, Int.negSucc 67163, Int.negSucc 779,
    Int.ofNat 22495, Int.negSucc 16408, Int.ofNat 6193, Int.negSucc 676, Int.negSucc 802, Int.ofNat 687, Int.negSucc 338, Int.ofNat 125
],
  [
    Int.ofNat 897765395768, Int.negSucc 1719906261355, Int.ofNat 1567445492312, Int.negSucc 1502207876424, Int.ofNat 1644297218615, Int.negSucc 1960748375690, Int.ofNat 2262360980047, Int.negSucc 2311552202229,
    Int.ofNat 1968685853094, Int.negSucc 1280025150272, Int.ofNat 454033696736, Int.ofNat 252055206213, Int.negSucc 659773804881, Int.ofNat 737301907534, Int.negSucc 581072516474, Int.ofNat 339770241273,
    Int.negSucc 135083338689, Int.ofNat 21018730377, Int.ofNat 10466296448, Int.ofNat 2439442061, Int.negSucc 22855196933, Int.ofNat 30841207365, Int.negSucc 23456724938, Int.ofNat 7402376597,
    Int.ofNat 8240852594, Int.negSucc 16657693120, Int.ofNat 15517116349, Int.negSucc 7292642020, Int.negSucc 2431289208, Int.ofNat 8238798755, Int.negSucc 7884929073, Int.ofNat 3173629076,
    Int.ofNat 1895901814, Int.negSucc 4128146784, Int.ofNat 3004273255, Int.negSucc 357606992, Int.negSucc 1542139531, Int.ofNat 1677753167, Int.negSucc 597249289, Int.negSucc 472822780,
    Int.ofNat 765545923, Int.negSucc 374588523, Int.negSucc 138722409, Int.ofNat 326195112, Int.negSucc 174546740, Int.negSucc 47824869, Int.ofNat 135671269, Int.negSucc 72767201,
    Int.negSucc 29563705, Int.ofNat 52773990, Int.negSucc 13686754, Int.negSucc 5475539, Int.ofNat 9125765, Int.negSucc 12928800, Int.ofNat 4044212, Int.ofNat 9530860,
    Int.negSucc 9485346, Int.negSucc 3288163, Int.ofNat 8410336, Int.ofNat 1663365, Int.negSucc 3956078, Int.negSucc 752961, Int.ofNat 683211, Int.negSucc 560756,
    Int.ofNat 15457, Int.ofNat 526926, Int.negSucc 173552, Int.negSucc 104519, Int.ofNat 133117, Int.negSucc 48048, Int.negSucc 11710, Int.ofNat 20905,
    Int.negSucc 10157, Int.ofNat 1950, Int.ofNat 267, Int.ofNat 21, Int.negSucc 401, Int.ofNat 402, Int.negSucc 246, Int.ofNat 112
]
]

private def st_LHA_ccc3_p5 : List (List Int) := [
  [
    Int.negSucc 230948967916, Int.ofNat 506120742298, Int.negSucc 598740456443, Int.ofNat 640670614383, Int.negSucc 526960774286, Int.ofNat 206532058073, Int.ofNat 281662072105, Int.negSucc 815847479497,
    Int.ofNat 1240552951330, Int.negSucc 1433844813866, Int.ofNat 1358653635570, Int.negSucc 1072670897371, Int.ofNat 694401502447, Int.negSucc 346537897721, Int.ofNat 107561568326, Int.ofNat 6404382536,
    Int.negSucc 27654824602, Int.ofNat 6215897935, Int.ofNat 17496840044, Int.negSucc 24789427479, Int.ofNat 15806233811, Int.ofNat 226491633, Int.negSucc 13719920441, Int.ofNat 19071912488,
    Int.negSucc 15465248340, Int.ofNat 5983377046, Int.ofNat 4169661990, Int.negSucc 10094171051, Int.ofNat 9610879307, Int.negSucc 4258823966, Int.negSucc 1953100468, Int.ofNat 5270548733,
    Int.negSucc 4500859933, Int.ofNat 1270275496, Int.ofNat 1659920378, Int.negSucc 2503716986, Int.ofNat 1407662182, Int.ofNat 217015015, Int.negSucc 1066182205, Int.ofNat 832254276,
    Int.negSucc 102266882, Int.negSucc 398950623, Int.ofNat 392598068, Int.negSucc 91540987, Int.negSucc 143981763, Int.ofNat 160033908, Int.negSucc 43899041, Int.negSucc 54577193,
    Int.ofNat 54650461, Int.negSucc 9169380, Int.negSucc 8456151, Int.ofNat 14529318, Int.negSucc 13614957, Int.negSucc 2005411, Int.ofNat 12369838, Int.negSucc 5195203,
    Int.negSucc 6943039, Int.ofNat 5640870, Int.ofNat 4766307, Int.negSucc 2458948, Int.negSucc 2286971, Int.ofNat 404941, Int.negSucc 222333, Int.negSucc 282934,
    Int.ofNat 615063, Int.ofNat 18297, Int.negSucc 263808, Int.ofNat 151187, Int.ofNat 15647, Int.negSucc 70871, Int.ofNat 42327, Int.negSucc 5265,
    Int.negSucc 9515, Int.ofNat 8430, Int.negSucc 3775, Int.ofNat 885, Int.ofNat 76, Int.negSucc 182, Int.ofNat 99, Int.negSucc 35
],
  [
    Int.negSucc 560259075291, Int.ofNat 1073915899867, Int.negSucc 977887921991, Int.ofNat 928863357193, Int.negSucc 997263299174, Int.ofNat 1163726635342, Int.negSucc 1318120756058, Int.ofNat 1323709390439,
    Int.negSucc 1102917898436, Int.ofNat 687493471111, Int.negSucc 202404392571, Int.negSucc 202246139483, Int.ofNat 425884845952, Int.negSucc 455383586848, Int.ofNat 351794423352, Int.negSucc 204088485244,
    Int.ofNat 82637426647, Int.negSucc 16614395244, Int.negSucc 1073109395, Int.negSucc 5954102796, Int.ofNat 16102237965, Int.negSucc 18458614160, Int.ofNat 12168182183, Int.negSucc 1731591454,
    Int.negSucc 7396697716, Int.ofNat 11449521083, Int.negSucc 9529797196, Int.ofNat 3612563858, Int.ofNat 2644240201, Int.negSucc 5953770682, Int.ofNat 5200697561, Int.negSucc 1799111540,
    Int.negSucc 1582317443, Int.ofNat 2940186413, Int.negSucc 2064040903, Int.ofNat 221540763, Int.ofNat 1081075368, Int.negSucc 1186550057, Int.ofNat 467871197, Int.ofNat 272448115,
    Int.negSucc 515733749, Int.ofNat 292936578, Int.ofNat 37864665, Int.negSucc 188803640, Int.ofNat 132956270, Int.negSucc 4923007, Int.negSucc 64432592, Int.ofNat 44497453,
    Int.negSucc 7132043, Int.negSucc 8702678, Int.ofNat 21546747, Int.negSucc 13481222, Int.negSucc 10373369, Int.ofNat 13368142, Int.ofNat 1645305, Int.negSucc 8721426,
    Int.ofNat 663680, Int.ofNat 6332211, Int.ofNat 601975, Int.negSucc 2911966, Int.negSucc 832902, Int.negSucc 96365, Int.negSucc 67170, Int.ofNat 505164,
    Int.ofNat 51668, Int.negSucc 190662, Int.ofNat 97964, Int.ofNat 9041, Int.negSucc 40490, Int.ofNat 24148, Int.negSucc 6236, Int.negSucc 59,
    Int.ofNat 803, Int.negSucc 1091, Int.ofNat 1508, Int.negSucc 1503, Int.ofNat 1097, Int.negSucc 623, Int.ofNat 288, Int.negSucc 111
],
  [
    Int.ofNat 77294322934, Int.negSucc 181905880245, Int.ofNat 239570394127, Int.negSucc 267787000257, Int.ofNat 204108225757, Int.negSucc 19637311936, Int.negSucc 260032401078, Int.ofNat 560818612649,
    Int.negSucc 790988566648, Int.ofNat 881542342625, Int.negSucc 815411228438, Int.ofNat 631077231601, Int.negSucc 400495318110, Int.ofNat 194999015779, Int.negSucc 57690065967, Int.negSucc 5457782279,
    Int.ofNat 15754453417, Int.negSucc 3144988958, Int.negSucc 9477704288, Int.ofNat 12392970247, Int.negSucc 6571964308, Int.negSucc 2400520611, Int.ofNat 9258433918, Int.negSucc 11253000982,
    Int.ofNat 8328115444, Int.negSucc 2456831984, Int.negSucc 3349003208, Int.ofNat 6413659990, Int.negSucc 5679125639, Int.ofNat 2227918442, Int.ofNat 1508848548, Int.negSucc 3372754447,
    Int.ofNat 2753346255, Int.negSucc 713397025, Int.negSucc 1076782869, Int.ofNat 1577065185, Int.negSucc 892683437, Int.negSucc 106182746, Int.ofNat 641909485, Int.negSucc 532154874,
    Int.ofNat 101747530, Int.ofNat 208936167, Int.negSucc 231199073, Int.ofNat 84331322, Int.ofNat 56029936, Int.negSucc 86574545, Int.ofNat 32181764, Int.ofNat 10546702,
    Int.negSucc 20498684, Int.ofNat 21668415, Int.negSucc 812684, Int.negSucc 21548767, Int.ofNat 7081069, Int.ofNat 13866955, Int.negSucc 7949973, Int.negSucc 8204853,
    Int.ofNat 7636647, Int.ofNat 5288134, Int.negSucc 3931169, Int.negSucc 2258977, Int.ofNat 408581, Int.negSucc 126954, Int.ofNat 236062, Int.ofNat 337166,
    Int.negSucc 149454, Int.negSucc 62698, Int.ofNat 89684, Int.negSucc 22771, Int.negSucc 24801, Int.ofNat 24944, Int.negSucc 6667, Int.negSucc 4501,
    Int.ofNat 5361, Int.negSucc 2457, Int.ofNat 309, Int.ofNat 372, Int.negSucc 328, Int.ofNat 157, Int.negSucc 52, Int.ofNat 11
],
  [
    Int.ofNat 343295797519, Int.negSucc 654783688439, Int.ofNat 587480773731, Int.negSucc 547052734594, Int.ofNat 580397526265, Int.negSucc 678309204475, Int.ofNat 773994549434, Int.negSucc 782561022881,
    Int.ofNat 654407250687, Int.negSucc 406975630864, Int.ofNat 115482936237, Int.ofNat 128635248987, Int.negSucc 263709812306, Int.ofNat 281290692927, Int.negSucc 218231727009, Int.ofNat 128404315959,
    Int.negSucc 54339446072, Int.ofNat 13508720296, Int.negSucc 1515282754, Int.ofNat 4209218363, Int.negSucc 8915674791, Int.ofNat 9485754743, Int.negSucc 5629645681, Int.negSucc 41647410,
    Int.ofNat 4651207131, Int.negSucc 6386659342, Int.ofNat 4992155618, Int.negSucc 1641365248, Int.negSucc 1716719395, Int.ofNat 3384098849, Int.negSucc 2854631223, Int.ofNat 936352244,
    Int.ofNat 917836238, Int.negSucc 1639392679, Int.ofNat 1148512974, Int.negSucc 134714578, Int.negSucc 580186768, Int.ofNat 644608798, Int.negSucc 268898738, Int.negSucc 130695564,
    Int.ofNat 269105811, Int.negSucc 158101478, Int.negSucc 7382229, Int.ofNat 93370127, Int.negSucc 74311655, Int.ofNat 5471788, Int.ofNat 30647763, Int.negSucc 24448491,
    Int.ofNat 11781913, Int.ofNat 10675174, Int.negSucc 24503039, Int.negSucc 2337107, Int.ofNat 21156702, Int.negSucc 3158867, Int.negSucc 14758419, Int.ofNat 5582182,
    Int.ofNat 9182538, Int.negSucc 2841347, Int.negSucc 3705628, Int.ofNat 7185, Int.ofNat 159287, Int.ofNat 120023, Int.ofNat 318217, Int.ofNat 36795,
    Int.negSucc 120710, Int.ofNat 10365, Int.ofNat 45863, Int.negSucc 22348, Int.negSucc 9459, Int.ofNat 13655, Int.negSucc 2129, Int.negSucc 5886,
    Int.ofNat 5640, Int.negSucc 1935, Int.negSucc 788, Int.ofNat 1554, Int.negSucc 1221, Int.ofNat 681, Int.negSucc 302, Int.ofNat 112
],
  [
    Int.negSucc 33709624072, Int.ofNat 81056008976, Int.negSucc 110105634646, Int.ofNat 124801349331, Int.negSucc 92622708213, Int.negSucc 3853401046, Int.ofNat 154798541663, Int.negSucc 323503332461,
    Int.ofNat 460245828113, Int.negSucc 523583653035, Int.ofNat 498281917760, Int.negSucc 400630344651, Int.ofNat 268816883632, Int.negSucc 144436755590, Int.ofNat 55516526922, Int.negSucc 9218639519,
    Int.negSucc 4242288079, Int.ofNat 1409096833, Int.ofNat 3985027232, Int.negSucc 5381705789, Int.ofNat 2549644564, Int.ofNat 1804817362, Int.negSucc 4984705969, Int.ofNat 5657212635,
    Int.negSucc 3924494205, Int.ofNat 870361216, Int.ofNat 1985785311, Int.negSucc 3370282595, Int.ofNat 2838159590, Int.negSucc 1001399497, Int.negSucc 888779609, Int.ofNat 1769416581,
    Int.negSucc 1381411821, Int.ofNat 312842612, Int.ofNat 578582795, Int.negSucc 794363367, Int.ofNat 422602504, Int.ofNat 73842013, Int.negSucc 317268270, Int.ofNat 244130400,
    Int.negSucc 29100012, Int.negSucc 106468671, Int.ofNat 101218782, Int.negSucc 26604331, Int.negSucc 38043122, Int.ofNat 42005990, Int.negSucc 5959035, Int.negSucc 12987651,
    Int.ofNat 19072599, Int.negSucc 12376356, Int.negSucc 17913522, Int.ofNat 20835125, Int.ofNat 7660342, Int.negSucc 18772176, Int.ofNat 192235, Int.ofNat 12514945,
    Int.negSucc 722776, Int.negSucc 5029845, Int.negSucc 244862, Int.ofNat 285401, Int.negSucc 386284, Int.ofNat 554749, Int.ofNat 420537, Int.negSucc 419409,
    Int.negSucc 57432, Int.ofNat 234236, Int.negSucc 100138, Int.negSucc 45758, Int.ofNat 70620, Int.negSucc 27216, Int.negSucc 8691, Int.ofNat 16058,
    Int.negSucc 8818, Int.ofNat 1518, Int.ofNat 1485, Int.negSucc 1635, Int.ofNat 967, Int.negSucc 421, Int.ofNat 146, Int.negSucc 41
],
  [
    Int.negSucc 218497084551, Int.ofNat 412701358565, Int.negSucc 360009943179, Int.ofNat 324452852085, Int.negSucc 342582229737, Int.ofNat 412922811471, Int.negSucc 492766397319, Int.ofNat 523096097195,
    Int.negSucc 464600009183, Int.ofNat 321219016733, Int.negSucc 137237360029, Int.negSucc 27992300153, Int.ofNat 130397391493, Int.negSucc 158664792768, Int.ofNat 131735354231, Int.negSucc 82106416892,
    Int.ofNat 37521322175, Int.negSucc 11028203359, Int.ofNat 1750733590, Int.negSucc 1937879893, Int.ofNat 4070418579, Int.negSucc 4333892615, Int.ofNat 2412978654, Int.ofNat 316297643,
    Int.negSucc 2402721367, Int.ofNat 3050790011, Int.negSucc 2253067117, Int.ofNat 628992546, Int.ofNat 911706220, Int.negSucc 1617834523, Int.ofNat 1300554933, Int.negSucc 372907296,
    Int.negSucc 475243647, Int.ofNat 762973866, Int.negSucc 490065240, Int.ofNat 10164702, Int.ofNat 289463768, Int.negSucc 275213551, Int.ofNat 78093711, Int.ofNat 95343839,
    Int.negSucc 123942231, Int.ofNat 47030795, Int.ofNat 32741584, Int.negSucc 58536081, Int.ofNat 25816997, Int.ofNat 16881119, Int.negSucc 26801672, Int.ofNat 16595340,
    Int.ofNat 5218318, Int.negSucc 25709989, Int.ofNat 9993083, Int.ofNat 17439284, Int.negSucc 14305073, Int.negSucc 6877260, Int.ofNat 10871313, Int.ofNat 3212778,
    Int.negSucc 4123768, Int.negSucc 1634438, Int.negSucc 240501, Int.negSucc 378970, Int.ofNat 809966, Int.ofNat 659566, Int.negSucc 616025, Int.negSucc 148155,
    Int.ofNat 372068, Int.negSucc 115074, Int.negSucc 98230, Int.ofNat 98852, Int.negSucc 18737, Int.negSucc 23402, Int.ofNat 19299, Int.negSucc 3806,
    Int.negSucc 3590, Int.ofNat 3339, Int.negSucc 1092, Int.negSucc 255, Int.ofNat 543, Int.negSucc 387, Int.ofNat 193, Int.negSucc 76
],
  [
    Int.ofNat 49950799336, Int.negSucc 100513005894, Int.ofNat 101409598045, Int.negSucc 98841656481, Int.ofNat 85089697504, Int.negSucc 50408635487, Int.negSucc 11020629723, Int.ofNat 94350279426,
    Int.negSucc 182053739239, Int.ofNat 249662859653, Int.negSucc 276940919195, Int.ofNat 257832429451, Int.negSucc 203059979945, Int.ofNat 133985715426, Int.negSucc 71958736509, Int.ofNat 29603521155,
    Int.negSucc 8306392925, Int.ofNat 1695891399, Int.negSucc 1492540961, Int.ofNat 1930289924, Int.negSucc 976572018, Int.negSucc 837235658, Int.ofNat 2267891182, Int.negSucc 2547886605,
    Int.ofNat 1685886996, Int.negSucc 249086752, Int.negSucc 1025777302, Int.ofNat 1562337750, Int.negSucc 1222654691, Int.ofNat 341711839, Int.ofNat 492056351, Int.negSucc 809625942,
    Int.ofNat 558881912, Int.negSucc 51152892, Int.negSucc 309852657, Int.ofNat 328959859, Int.negSucc 116233361, Int.negSucc 97295428, Int.ofNat 151835926, Int.negSucc 60676519,
    Int.negSucc 43643454, Int.ofNat 74590460, Int.negSucc 32734270, Int.negSucc 29254633, Int.ofNat 45624343, Int.negSucc 17957118, Int.negSucc 11839176, Int.ofNat 27378087,
    Int.negSucc 20452431, Int.negSucc 11028515, Int.ofNat 25466720, Int.negSucc 1458352, Int.negSucc 15971923, Int.ofNat 5101326, Int.ofNat 8785568, Int.negSucc 1886885,
    Int.negSucc 3399147, Int.negSucc 1062316, Int.negSucc 652635, Int.ofNat 1227431, Int.ofNat 1226545, Int.negSucc 1034738, Int.negSucc 387421, Int.ofNat 713195,
    Int.negSucc 139390, Int.negSucc 258098, Int.ofNat 193898, Int.ofNat 774, Int.negSucc 76489, Int.ofNat 45362, Int.negSucc 779, Int.negSucc 15367,
    Int.ofNat 11080, Int.negSucc 3273, Int.negSucc 839, Int.ofNat 1615, Int.negSucc 1114, Int.ofNat 542, Int.negSucc 210, Int.ofNat 68
],
  [
    Int.ofNat 126609224391, Int.negSucc 237879191435, Int.ofNat 204092963109, Int.negSucc 180048009094, Int.ofNat 190146214453, Int.negSucc 237301710250, Int.ofNat 299049825144, Int.negSucc 339817984895,
    Int.ofNat 331257188376, Int.negSucc 267788208828, Int.ofNat 168552380046, Int.negSucc 65895310673, Int.negSucc 11362849706, Int.ofNat 50037270635, Int.negSucc 54412343691, Int.ofNat 39340087498,
    Int.negSucc 20374443127, Int.ofNat 7006094259, Int.negSucc 1296946060, Int.ofNat 649501578, Int.negSucc 1532552669, Int.ofNat 1790881956, Int.negSucc 1039398041, Int.negSucc 145488135,
    Int.ofNat 1045616898, Int.negSucc 1294482845, Int.ofNat 908707721, Int.negSucc 189961851, Int.negSucc 444367220, Int.ofNat 694940388, Int.negSucc 495061695, Int.ofNat 67350336,
    Int.ofNat 271172131, Int.negSucc 332410691, Int.ofNat 143205531, Int.ofNat 81646398, Int.negSucc 170815344, Int.ofNat 101917641, Int.ofNat 32423516, Int.negSucc 95505670,
    Int.ofNat 59710384, Int.ofNat 10239787, Int.negSucc 58714555, Int.ofNat 42651315, Int.ofNat 9245139, Int.negSucc 31928735, Int.ofNat 24112838, Int.negSucc 4525276,
    Int.negSucc 26148585, Int.ofNat 24522625, Int.ofNat 15208568, Int.negSucc 21568308, Int.negSucc 5155554, Int.ofNat 13604148, Int.ofNat 3183527, Int.negSucc 5084449,
    Int.negSucc 3363524, Int.negSucc 883123, Int.ofNat 2397055, Int.ofNat 1654861, Int.negSucc 1791229, Int.negSucc 459036, Int.ofNat 1141768, Int.negSucc 267657,
    Int.negSucc 401714, Int.ofNat 314301, Int.ofNat 731, Int.negSucc 121963, Int.ofNat 69630, Int.ofNat 481, Int.negSucc 23042, Int.ofNat 14819,
    Int.negSucc 3345, Int.negSucc 1625, Int.ofNat 1946, Int.negSucc 1008, Int.ofNat 321, Int.negSucc 45, Int.negSucc 17, Int.ofNat 16
]
]

private def st_LHA_ccc3_p6 : List (List Int) := [
  [
    Int.negSucc 70769519165, Int.ofNat 134060248995, Int.negSucc 117070528899, Int.ofNat 102362147218, Int.negSucc 97885778768, Int.ofNat 100343326417, Int.negSucc 96448657714, Int.ofNat 72406335960,
    Int.negSucc 24481992471, Int.negSucc 36838984825, Int.ofNat 92124142511, Int.negSucc 123703960309, Int.ofNat 124742442358, Int.negSucc 101251969720, Int.ofNat 66982872079, Int.negSucc 35474218879,
    Int.ofNat 14276085455, Int.negSucc 3966752625, Int.ofNat 812949591, Int.negSucc 509449524, Int.ofNat 394955125, Int.ofNat 186629875, Int.negSucc 835171788, Int.ofNat 1054212700,
    Int.negSucc 720922562, Int.ofNat 100406701, Int.ofNat 453496614, Int.negSucc 650197480, Int.ofNat 461406840, Int.negSucc 65026825, Int.negSucc 271132229, Int.ofNat 337129611,
    Int.negSucc 168904676, Int.negSucc 73723659, Int.ofNat 193456087, Int.negSucc 121734917, Int.negSucc 21247931, Int.ofNat 119372886, Int.negSucc 93688112, Int.negSucc 13731878,
    Int.ofNat 76003506, Int.negSucc 69848503, Int.ofNat 9326201, Int.ofNat 56331052, Int.negSucc 49007687, Int.ofNat 4316837, Int.ofNat 21112964, Int.negSucc 36173139,
    Int.ofNat 13611207, Int.ofNat 32391593, Int.negSucc 22951979, Int.negSucc 18308177, Int.ofNat 18020604, Int.ofNat 9918751, Int.negSucc 7067354, Int.negSucc 6190258,
    Int.negSucc 1166236, Int.ofNat 3780393, Int.ofNat 2307547, Int.negSucc 2763431, Int.negSucc 669811, Int.ofNat 1758707, Int.negSucc 369160, Int.negSucc 662313,
    Int.ofNat 462141, Int.ofNat 53461, Int.negSucc 207265, Int.ofNat 87780, Int.ofNat 25860, Int.negSucc 44380, Int.ofNat 17864, Int.ofNat 2748,
    Int.negSucc 7081, Int.ofNat 3962, Int.negSucc 822, Int.negSucc 452, Int.ofNat 558, Int.negSucc 337, Int.ofNat 150, Int.negSucc 54
],
  [
    Int.negSucc 45667998557, Int.ofNat 87211403116, Int.negSucc 78142412465, Int.ofNat 72114685199, Int.negSucc 77113361722, Int.ofNat 96110097263, Int.negSucc 124588240269, Int.ofNat 151972233433,
    Int.negSucc 166472821122, Int.ofNat 160636872702, Int.negSucc 134824463134, Int.ofNat 96621884027, Int.negSucc 57002516016, Int.ofNat 25270987811, Int.negSucc 5802934246, Int.negSucc 2397797964,
    Int.ofNat 3478982966, Int.negSucc 1927369310, Int.ofNat 565077289, Int.negSucc 210200799, Int.ofNat 455088479, Int.negSucc 635899549, Int.ofNat 480494693, Int.negSucc 67280852,
    Int.negSucc 309578375, Int.ofNat 461485850, Int.negSucc 342026242, Int.ofNat 58123057, Int.ofNat 187297552, Int.negSucc 274670685, Int.ofNat 152810665, Int.ofNat 49952863,
    Int.negSucc 179042890, Int.ofNat 161127573, Int.negSucc 10598332, Int.negSucc 114104802, Int.ofNat 131289970, Int.negSucc 48813240, Int.negSucc 67838962, Int.ofNat 95254425,
    Int.negSucc 42311369, Int.negSucc 25596508, Int.ofNat 69741844, Int.negSucc 36418851, Int.negSucc 24896144, Int.ofNat 38141214, Int.negSucc 24488259, Int.negSucc 4954580,
    Int.ofNat 39553804, Int.negSucc 19726953, Int.negSucc 28865455, Int.ofNat 20016771, Int.ofNat 16319160, Int.negSucc 7865983, Int.negSucc 9387760, Int.negSucc 2203040,
    Int.ofNat 5811476, Int.ofNat 3354906, Int.negSucc 4378078, Int.negSucc 910865, Int.ofNat 2791120, Int.negSucc 626862, Int.negSucc 1076237, Int.ofNat 759059,
    Int.ofNat 105204, Int.negSucc 358210, Int.ofNat 142562, Int.ofNat 55788, Int.negSucc 82195, Int.ofNat 30128, Int.ofNat 7793, Int.negSucc 14458,
    Int.ofNat 7628, Int.negSucc 1406, Int.negSucc 973, Int.ofNat 1092, Int.negSucc 630, Int.ofNat 267, Int.negSucc 91, Int.ofNat 26
],
  [
    Int.ofNat 61458830150, Int.negSucc 116451752791, Int.ofNat 101713745535, Int.negSucc 89361597708, Int.ofNat 88181605601, Int.negSucc 98551698415, Int.ofNat 111546789746, Int.negSucc 114515652333,
    Int.ofNat 98994448070, Int.negSucc 65966264122, Int.ofNat 25118302243, Int.ofNat 10722836498, Int.negSucc 32262210729, Int.ofNat 37439721615, Int.negSucc 30708512889, Int.ofNat 19299953891,
    Int.negSucc 9176730863, Int.ofNat 3046886701, Int.negSucc 583787347, Int.ofNat 142914529, Int.negSucc 196596090, Int.ofNat 90311690, Int.ofNat 171929486, Int.negSucc 350743137,
    Int.ofNat 302541634, Int.negSucc 105884937, Int.negSucc 112266024, Int.ofNat 194583184, Int.negSucc 129767054, Int.negSucc 16327184, Int.ofNat 134866587, Int.negSucc 120421686,
    Int.ofNat 17671053, Int.ofNat 106079422, Int.negSucc 141849822, Int.ofNat 57372038, Int.ofNat 51142117, Int.negSucc 120865056, Int.ofNat 87552636, Int.ofNat 14124615,
    Int.negSucc 72743003, Int.ofNat 74466553, Int.negSucc 18212209, Int.negSucc 51773957, Int.ofNat 49481081, Int.negSucc 8759052, Int.negSucc 17747288, Int.ofNat 38200670,
    Int.negSucc 14597891, Int.negSucc 34666273, Int.ofNat 19721497, Int.ofNat 21038307, Int.negSucc 7801617, Int.negSucc 12258708, Int.negSucc 3646513, Int.ofNat 8091776,
    Int.ofNat 4602768, Int.negSucc 6372790, Int.negSucc 1146858, Int.ofNat 4084789, Int.negSucc 989531, Int.negSucc 1588771, Int.ofNat 1144195, Int.ofNat 165550,
    Int.negSucc 546548, Int.ofNat 207445, Int.ofNat 94461, Int.negSucc 125034, Int.ofNat 39964, Int.ofNat 15900, Int.negSucc 21908, Int.ofNat 9596,
    Int.negSucc 554, Int.negSucc 1985, Int.ofNat 1490, Int.negSucc 621, Int.ofNat 152, Int.negSucc 2, Int.negSucc 19, Int.ofNat 11
],
  [
    Int.negSucc 9410846649, Int.ofNat 16383879700, Int.negSucc 10710497860, Int.ofNat 5364969875, Int.negSucc 2758050625, Int.ofNat 2024359134, Int.ofNat 505175479, Int.negSucc 8368115789,
    Int.ofNat 21990594676, Int.negSucc 37713547834, Int.ofNat 49776424445, Int.negSucc 53547572757, Int.ofNat 48092561921, Int.negSucc 36219779053, Int.ofNat 22648805272, Int.negSucc 11391756101,
    Int.ofNat 4300487828, Int.negSucc 1001265398, Int.ofNat 17208687, Int.ofNat 83121322, Int.negSucc 94367781, Int.ofNat 164388866, Int.negSucc 219402087, Int.ofNat 152727236,
    Int.negSucc 28476642, Int.negSucc 77619239, Int.ofNat 94552103, Int.negSucc 23927871, Int.negSucc 46064013, Int.ofNat 75639924, Int.negSucc 12831653, Int.negSucc 76010864,
    Int.ofNat 119195782, Int.negSucc 87141760, Int.negSucc 25229767, Int.ofNat 106803594, Int.negSucc 112116042, Int.ofNat 44140511, Int.ofNat 59171665, Int.negSucc 89404972,
    Int.ofNat 50599515, Int.ofNat 11017350, Int.negSucc 64340075, Int.ofNat 44199672, Int.ofNat 12029962, Int.negSucc 31355518, Int.ofNat 30289580, Int.negSucc 5068087,
    Int.negSucc 34692124, Int.ofNat 19601477, Int.ofNat 21397913, Int.negSucc 7473453, Int.negSucc 12789555, Int.negSucc 5910263, Int.ofNat 9813666, Int.ofNat 6598661,
    Int.negSucc 8700415, Int.negSucc 1657154, Int.ofNat 5814877, Int.negSucc 1420123, Int.negSucc 2331758, Int.ofNat 1674912, Int.ofNat 279810, Int.negSucc 829980,
    Int.ofNat 289758, Int.ofNat 168409, Int.negSucc 193338, Int.ofNat 48156, Int.ofNat 35868, Int.negSucc 36301, Int.ofNat 11685, Int.ofNat 2777,
    Int.negSucc 4916, Int.ofNat 2590, Int.negSucc 604, Int.negSucc 162, Int.ofNat 246, Int.negSucc 149, Int.ofNat 65, Int.negSucc 22
],
  [
    Int.negSucc 24529448740, Int.ofNat 47962226196, Int.negSucc 45415638439, Int.ofNat 43298183066, Int.negSucc 43455900914, Int.ofNat 46605062817, Int.negSucc 51629283414, Int.ofNat 55979378975,
    Int.negSucc 56772993091, Int.ofNat 52274198275, Int.negSucc 42731520180, Int.ofNat 30296935175, Int.negSucc 17960870009, Int.ofNat 8227005359, Int.negSucc 2216928182, Int.negSucc 440860779,
    Int.ofNat 955069796, Int.negSucc 635573954, Int.ofNat 271991181, Int.negSucc 140737571, Int.ofNat 134675772, Int.negSucc 127328874, Int.ofNat 57837231, Int.ofNat 36843613,
    Int.negSucc 87047338, Int.ofNat 91509857, Int.negSucc 46901312, Int.ofNat 19265187, Int.negSucc 15791625, Int.ofNat 35854051, Int.negSucc 55338865, Int.ofNat 22808262,
    Int.ofNat 32166790, Int.negSucc 94782086, Int.ofNat 106477172, Int.negSucc 42484051, Int.negSucc 37841604, Int.ofNat 101569845, Int.negSucc 89958009, Int.ofNat 12338743,
    Int.ofNat 49096047, Int.negSucc 74599691, Int.ofNat 41893606, Int.ofNat 24963807, Int.negSucc 43475637, Int.ofNat 25440581, Int.negSucc 3255794, Int.negSucc 29724479,
    Int.ofNat 22679083, Int.ofNat 17408731, Int.negSucc 7921559, Int.negSucc 9972021, Int.negSucc 8696966, Int.ofNat 10251701, Int.ofNat 9457853, Int.negSucc 11182871,
    Int.negSucc 2490505, Int.ofNat 8013474, Int.negSucc 2005980, Int.negSucc 3295184, Int.ofNat 2438199, Int.ofNat 385157, Int.negSucc 1226690, Int.ofNat 436833,
    Int.ofNat 257073, Int.negSucc 296212, Int.ofNat 69993, Int.ofNat 60628, Int.negSucc 58343, Int.ofNat 17020, Int.ofNat 6337, Int.negSucc 8925,
    Int.ofNat 4375, Int.negSucc 811, Int.negSucc 459, Int.ofNat 521, Int.negSucc 296, Int.ofNat 124, Int.negSucc 42, Int.ofNat 12
],
  [
    Int.ofNat 20499248761, Int.negSucc 39202697166, Int.ofNat 34987590469, Int.negSucc 31067071290, Int.ofNat 29729161875, Int.negSucc 31217257529, Int.ofNat 33437179349, Int.negSucc 33324868572,
    Int.ofNat 28749477800, Int.negSucc 19895439679, Int.ofNat 9076145789, Int.ofNat 525929722, Int.negSucc 6582058639, Int.ofNat 8477500161, Int.negSucc 7272745573, Int.ofNat 4714522875,
    Int.negSucc 2327618556, Int.ofNat 820169425, Int.negSucc 177947111, Int.ofNat 30679849, Int.negSucc 15299180, Int.negSucc 12827703, Int.ofNat 80057371, Int.negSucc 112932815,
    Int.ofNat 110912324, Int.negSucc 73616807, Int.ofNat 35676572, Int.negSucc 19437357, Int.ofNat 1091484, Int.ofNat 10096043, Int.negSucc 46646969, Int.ofNat 78098917,
    Int.negSucc 81334570, Int.ofNat 52033515, Int.ofNat 23524908, Int.negSucc 78830046, Int.ofNat 90340458, Int.negSucc 51446247, Int.negSucc 27707599, Int.ofNat 67330130,
    Int.negSucc 58478408, Int.ofNat 17806388, Int.ofNat 39390188, Int.negSucc 46268950, Int.ofNat 14324203, Int.ofNat 7987936, Int.negSucc 28588296, Int.ofNat 22163039,
    Int.ofNat 12996038, Int.negSucc 11340076, Int.negSucc 3711651, Int.negSucc 10494322, Int.ofNat 8081918, Int.ofNat 13021759, Int.negSucc 12952055, Int.negSucc 4000480,
    Int.ofNat 10460536, Int.negSucc 2511120, Int.negSucc 4508895, Int.ofNat 3377572, Int.ofNat 515250, Int.negSucc 1740329, Int.ofNat 643699, Int.ofNat 363780,
    Int.negSucc 433945, Int.ofNat 104628, Int.ofNat 90009, Int.negSucc 86643, Int.ofNat 24297, Int.ofNat 10419, Int.negSucc 13494, Int.ofNat 6177,
    Int.negSucc 840, Int.negSucc 854, Int.ofNat 784, Int.negSucc 390, Int.ofNat 138, Int.negSucc 35, Int.ofNat 5, Int.ofNat 0
],
  [
    Int.negSucc 4557691279, Int.ofNat 8031039254, Int.negSucc 5513875792, Int.ofNat 3163095212, Int.negSucc 2281167757, Int.ofNat 2841929920, Int.negSucc 3552204847, Int.ofNat 2755414523,
    Int.ofNat 317149175, Int.negSucc 5006424719, Int.ofNat 9578318908, Int.negSucc 12289774378, Int.ofNat 12319956167, Int.negSucc 10072708871, Int.ofNat 6760784775, Int.negSucc 3638036801,
    Int.ofNat 1466444596, Int.negSucc 331605018, Int.negSucc 62945495, Int.ofNat 129734662, Int.negSucc 110398981, Int.ofNat 103690698, Int.negSucc 93872778, Int.ofNat 59056549,
    Int.negSucc 10632550, Int.negSucc 45098911, Int.ofNat 72239780, Int.negSucc 84216766, Int.ofNat 74593513, Int.negSucc 54648293, Int.ofNat 32241870, Int.ofNat 9294061,
    Int.negSucc 46457533, Int.ofNat 80410049, Int.negSucc 83675583, Int.ofNat 40390503, Int.ofNat 17073476, Int.negSucc 73192931, Int.ofNat 83205513, Int.negSucc 37532688,
    Int.negSucc 15903567, Int.ofNat 59027683, Int.negSucc 57023365, Int.ofNat 10218379, Int.ofNat 22348904, Int.negSucc 33257710, Int.ofNat 27598289, Int.ofNat 8162344,
    Int.negSucc 20220695, Int.ofNat 4323811, Int.negSucc 9650052, Int.ofNat 2643306, Int.ofNat 16752226, Int.negSucc 13087632, Int.negSucc 6500533, Int.ofNat 12862185,
    Int.negSucc 2617784, Int.negSucc 6043385, Int.ofNat 4419681, Int.ofNat 751613, Int.negSucc 2409812, Int.ofNat 902906, Int.ofNat 518995, Int.negSucc 627659,
    Int.ofNat 151212, Int.ofNat 135761, Int.negSucc 129303, Int.ofNat 34025, Int.ofNat 18092, Int.negSucc 21099, Int.ofNat 8734, Int.negSucc 409,
    Int.negSucc 1791, Int.ofNat 1301, Int.negSucc 520, Int.ofNat 111, Int.ofNat 12, Int.negSucc 24, Int.ofNat 13, Int.negSucc 5
],
  [
    Int.negSucc 5622785947, Int.ofNat 11437431180, Int.negSucc 11838275765, Int.ofNat 12101795273, Int.negSucc 12008843151, Int.ofNat 11700299489, Int.negSucc 11541809620, Int.ofNat 11819887314,
    Int.negSucc 12406211571, Int.ofNat 12799072602, Int.negSucc 12376662458, Int.ofNat 10845607430, Int.negSucc 8381717115, Int.ofNat 5583742639, Int.negSucc 3087067996, Int.ofNat 1322058700,
    Int.negSucc 340026189, Int.negSucc 48973391, Int.ofNat 125283934, Int.negSucc 98151119, Int.ofNat 55213585, Int.negSucc 24081767, Int.negSucc 18899770, Int.ofNat 56001633,
    Int.negSucc 91045379, Int.ofNat 100777932, Int.negSucc 86164715, Int.ofNat 57157892, Int.negSucc 11492771, Int.negSucc 24122347, Int.ofNat 59748856, Int.negSucc 75743796,
    Int.ofNat 68253032, Int.negSucc 43235475, Int.negSucc 9193182, Int.ofNat 50714146, Int.negSucc 70476465, Int.ofNat 56956433, Int.negSucc 4860244, Int.negSucc 36125948,
    Int.ofNat 53900472, Int.negSucc 39985966, Int.negSucc 5636226, Int.ofNat 31127041, Int.negSucc 30389588, Int.ofNat 18301757, Int.ofNat 12851363, Int.negSucc 24786317,
    Int.ofNat 9898135, Int.negSucc 4861476, Int.negSucc 5233167, Int.ofNat 19305483, Int.negSucc 10825815, Int.negSucc 9818409, Int.ofNat 14621064, Int.negSucc 2033607,
    Int.negSucc 7777188, Int.ofNat 5382603, Int.ofNat 1134949, Int.negSucc 3199476, Int.ofNat 1191532, Int.ofNat 726213, Int.negSucc 879280, Int.ofNat 211227,
    Int.ofNat 200610, Int.negSucc 190542, Int.ofNat 47864, Int.ofNat 30421, Int.negSucc 33385, Int.ofNat 12868, Int.ofNat 479, Int.negSucc 3566,
    Int.ofNat 2303, Int.negSucc 785, Int.ofNat 61, Int.ofNat 111, Int.negSucc 89, Int.ofNat 44, Int.negSucc 16, Int.ofNat 5
]
]

private def st_LHA_ccc3_p7 : List (List Int) := [
  [
    Int.ofNat 6536592670, Int.negSucc 12673887001, Int.ofNat 11722423875, Int.negSucc 10765039521, Int.ofNat 10323062910, Int.negSucc 10514896852, Int.ofNat 10992677989, Int.negSucc 11106454226,
    Int.ofNat 10311092066, Int.negSucc 8451927187, Int.ofNat 5870771512, Int.negSucc 3197205939, Int.ofNat 1046060017, Int.ofNat 253509491, Int.negSucc 732171701, Int.ofNat 662445044,
    Int.negSucc 383467498, Int.ofNat 121766537, Int.ofNat 23763065, Int.negSucc 80322248, Int.ofNat 88316540, Int.negSucc 89546165, Int.ofNat 85073272, Int.negSucc 68094982,
    Int.ofNat 37562382, Int.ofNat 8284359, Int.negSucc 47200199, Int.ofNat 77246498, Int.negSucc 83375980, Int.ofNat 68671969, Int.negSucc 39851287, Int.negSucc 3023651,
    Int.ofNat 39470560, Int.negSucc 67730848, Int.ofNat 71759472, Int.negSucc 44949296, Int.ofNat 3251488, Int.ofNat 44279182, Int.negSucc 66612491, Int.ofNat 50580936,
    Int.negSucc 13667336, Int.negSucc 31372536, Int.ofNat 51275476, Int.negSucc 33925217, Int.ofNat 4825303, Int.ofNat 23175062, Int.negSucc 34478483, Int.ofNat 14135955,
    Int.ofNat 5804867, Int.negSucc 13418567, Int.ofNat 19132667, Int.negSucc 5917066, Int.negSucc 13360996, Int.ofNat 15027591, Int.negSucc 519247, Int.negSucc 9467288,
    Int.ofNat 5979243, Int.ofNat 1713407, Int.negSucc 4008222, Int.ofNat 1440080, Int.ofNat 980045, Int.negSucc 1161582, Int.ofNat 274398, Int.ofNat 279751,
    Int.negSucc 264336, Int.ofNat 64340, Int.ofNat 45988, Int.negSucc 48798, Int.ofNat 17961, Int.ofNat 1724, Int.negSucc 5856, Int.ofNat 3551,
    Int.negSucc 1082, Int.negSucc 23, Int.ofNat 240, Int.negSucc 167, Int.ofNat 77, Int.negSucc 28, Int.ofNat 8, Int.negSucc 2
],
  [
    Int.negSucc 2430322859, Int.ofNat 4576593042, Int.negSucc 3908875469, Int.ofNat 3265431774, Int.negSucc 2981073933, Int.ofNat 3057259214, Int.negSucc 3166007250, Int.ofNat 2868797974,
    Int.negSucc 1941951659, Int.ofNat 520966986, Int.ofNat 952014795, Int.negSucc 2009087535, Int.ofNat 2376249249, Int.negSucc 2107933951, Int.ofNat 1468923450, Int.negSucc 790104748,
    Int.ofNat 281739183, Int.negSucc 9844838, Int.negSucc 82480845, Int.ofNat 83258462, Int.negSucc 54455035, Int.ofNat 27369572, Int.ofNat 4116197, Int.negSucc 32878451,
    Int.ofNat 63238690, Int.negSucc 79571400, Int.ofNat 77881940, Int.negSucc 58562210, Int.ofNat 21709449, Int.ofNat 14095727, Int.negSucc 47997577, Int.ofNat 64238857,
    Int.negSucc 60597282, Int.ofNat 40594375, Int.negSucc 2095830, Int.negSucc 32343563, Int.ofNat 54726092, Int.negSucc 53298531, Int.ofNat 22156634, Int.ofNat 13162790,
    Int.negSucc 40886648, Int.ofNat 44392273, Int.negSucc 17715752, Int.negSucc 10974007, Int.ofNat 29027449, Int.negSucc 29859435, Int.ofNat 6234465, Int.ofNat 14101897,
    Int.negSucc 18645281, Int.ofNat 15368373, Int.ofNat 890136, Int.negSucc 16190556, Int.ofNat 13628821, Int.ofNat 1888667, Int.negSucc 10825145, Int.ofNat 5977734,
    Int.ofNat 2508592, Int.negSucc 4737560, Int.ofNat 1578076, Int.ofNat 1283079, Int.negSucc 1451180, Int.ofNat 326927, Int.ofNat 373896, Int.negSucc 347067,
    Int.ofNat 80933, Int.ofNat 65347, Int.negSucc 66775, Int.ofNat 23291, Int.ofNat 3683, Int.negSucc 8625, Int.ofNat 4836, Int.negSucc 1237,
    Int.negSucc 221, Int.ofNat 404, Int.negSucc 236, Int.ofNat 91, Int.negSucc 25, Int.ofNat 4, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 378163584, Int.ofNat 782404360, Int.negSucc 852691037, Int.ofNat 934139862, Int.negSucc 1025118918, Int.ofNat 1144083426, Int.negSucc 1331382090, Int.ofNat 1581101335,
    Int.negSucc 1837301585, Int.ofNat 1989360491, Int.negSucc 1948252826, Int.ofNat 1684916692, Int.negSucc 1263587336, Int.ofNat 799397839, Int.negSucc 406493305, Int.ofNat 149533493,
    Int.negSucc 26190611, Int.negSucc 625812, Int.negSucc 13662126, Int.ofNat 40112375, Int.negSucc 57371837, Int.ofNat 68345383, Int.negSucc 69249170, Int.ofNat 60997146,
    Int.negSucc 43074271, Int.ofNat 13592799, Int.ofNat 16788021, Int.negSucc 46459485, Int.ofNat 61886695, Int.negSucc 61993788, Int.ofNat 46018433, Int.negSucc 15497475,
    Int.negSucc 15758808, Int.ofNat 43984039, Int.negSucc 55220991, Int.ofNat 45394984, Int.negSucc 20069259, Int.negSucc 15992960, Int.ofNat 41246863, Int.negSucc 45383004,
    Int.ofNat 28468830, Int.ofNat 4492552, Int.negSucc 29658472, Int.ofNat 34231819, Int.negSucc 20856556, Int.negSucc 4942055, Int.ofNat 23071419, Int.negSucc 21104361,
    Int.ofNat 8018115, Int.ofNat 7978089, Int.negSucc 17210089, Int.ofNat 10333575, Int.ofNat 4805731, Int.negSucc 11486111, Int.ofNat 5231776, Int.ofNat 3457755,
    Int.negSucc 5259711, Int.ofNat 1545889, Int.ofNat 1617215, Int.negSucc 1715974, Int.ofNat 359481, Int.ofNat 478105, Int.negSucc 435450, Int.ofNat 98524,
    Int.ofNat 87585, Int.negSucc 88010, Int.ofNat 29953, Int.ofNat 5947, Int.negSucc 12104, Int.ofNat 6534, Int.negSucc 1470, Int.negSucc 477,
    Int.ofNat 631, Int.negSucc 334, Int.ofNat 113, Int.negSucc 21, Int.negSucc 1, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.ofNat 838283562, Int.negSucc 1672239335, Int.ofNat 1659122864, Int.negSucc 1634149797, Int.ofNat 1596640055, Int.negSucc 1542963288, Int.ofNat 1469358103, Int.negSucc 1363532295,
    Int.ofNat 1216830991, Int.negSucc 1022394969, Int.ofNat 795198641, Int.negSucc 558349436, Int.ofNat 350055231, Int.negSucc 192323023, Int.ofNat 99079550, Int.negSucc 56588416,
    Int.ofNat 48831063, Int.negSucc 52348667, Int.ofNat 55590473, Int.negSucc 52474873, Int.ofNat 41560298, Int.negSucc 26818338, Int.ofNat 6108238, Int.ofNat 13823670,
    Int.negSucc 34189475, Int.ofNat 47147061, Int.negSucc 50857601, Int.ofNat 43685106, Int.negSucc 24341434, Int.ofNat 1348048, Int.ofNat 23618691, Int.negSucc 39758570,
    Int.ofNat 43541717, Int.negSucc 34392069, Int.ofNat 11399669, Int.ofNat 13066978, Int.negSucc 32896152, Int.ofNat 38605509, Int.negSucc 24891348, Int.ofNat 2590227,
    Int.ofNat 20886192, Int.negSucc 31905527, Int.ofNat 22699418, Int.negSucc 4101127, Int.negSucc 15121020, Int.ofNat 24122160, Int.negSucc 14415735, Int.negSucc 1303478,
    Int.ofNat 12692287, Int.negSucc 15701769, Int.ofNat 5565488, Int.ofNat 7607920, Int.negSucc 11153312, Int.ofNat 3734463, Int.ofNat 4445563, Int.negSucc 5454258,
    Int.ofNat 1289857, Int.ofNat 1963504, Int.negSucc 1914859, Int.ofNat 352174, Int.ofNat 588717, Int.negSucc 520244, Int.ofNat 113046, Int.ofNat 112256,
    Int.negSucc 111227, Int.ofNat 37423, Int.ofNat 8504, Int.negSucc 16202, Int.ofNat 8616, Int.negSucc 1789, Int.negSucc 788, Int.ofNat 922,
    Int.negSucc 466, Int.ofNat 143, Int.negSucc 17, Int.negSucc 10, Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 461623264, Int.ofNat 915879483, Int.negSucc 889703596, Int.ofNat 849173384, Int.negSucc 790767636, Int.ofNat 719630483, Int.negSucc 633249724, Int.ofNat 538246517,
    Int.negSucc 435237612, Int.ofNat 334551785, Int.negSucc 241115394, Int.ofNat 165291773, Int.negSucc 109122973, Int.ofNat 73443276, Int.negSucc 52663812, Int.ofNat 39386168,
    Int.negSucc 28915308, Int.ofNat 15372018, Int.negSucc 1479683, Int.negSucc 15324125, Int.ofNat 28866654, Int.negSucc 40821836, Int.ofNat 46252627, Int.negSucc 45278478,
    Int.ofNat 37164326, Int.negSucc 20829139, Int.ofNat 1987519, Int.ofNat 19437997, Int.negSucc 34504447, Int.ofNat 41901883, Int.negSucc 38202539, Int.ofNat 22728669,
    Int.negSucc 2706142, Int.negSucc 19688005, Int.ofNat 33562920, Int.negSucc 35055403, Int.ofNat 24337704, Int.negSucc 2150371, Int.negSucc 18038631, Int.ofNat 29568291,
    Int.negSucc 27036515, Int.ofNat 9474129, Int.ofNat 9597720, Int.negSucc 21673979, Int.ofNat 21368398, Int.negSucc 6677095, Int.negSucc 8431382, Int.ofNat 15467215,
    Int.negSucc 12472339, Int.ofNat 243968, Int.ofNat 9555432, Int.negSucc 9686181, Int.ofNat 1673233, Int.ofNat 5283723, Int.negSucc 5232256, Int.ofNat 801270,
    Int.ofNat 2287032, Int.negSucc 2008810, Int.ofNat 288884, Int.ofNat 700090, Int.negSucc 590752, Int.ofNat 119552, Int.ofNat 138863, Int.negSucc 134635,
    Int.ofNat 44803, Int.ofNat 11412, Int.negSucc 20751, Int.ofNat 10987, Int.negSucc 2176, Int.negSucc 1147, Int.ofNat 1272, Int.negSucc 630,
    Int.ofNat 183, Int.negSucc 11, Int.negSucc 21, Int.ofNat 16, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 161146960, Int.negSucc 318089622, Int.ofNat 304777437, Int.negSucc 284030549, Int.ofNat 255921840, Int.negSucc 223243971, Int.ofNat 186568052, Int.negSucc 149784841,
    Int.ofNat 113462513, Int.negSucc 81953001, Int.ofNat 54528729, Int.negSucc 34352612, Int.ofNat 18128693, Int.negSucc 7218335, Int.negSucc 2774386, Int.ofNat 10527849,
    Int.negSucc 18545468, Int.ofNat 24833674, Int.negSucc 29327030, Int.ofNat 31150455, Int.negSucc 28689456, Int.ofNat 23526383, Int.negSucc 13600477, Int.ofNat 2668880,
    Int.ofNat 10067994, Int.negSucc 20421824, Int.ofNat 26837866, Int.negSucc 27965402, Int.ofNat 21425805, Int.negSucc 10905605, Int.negSucc 3657108, Int.ofNat 16240180,
    Int.negSucc 23591547, Int.ofNat 24009882, Int.negSucc 14821291, Int.ofNat 1714211, Int.ofNat 12236259, Int.negSucc 21030975, Int.ofNat 19063780, Int.negSucc 9963013,
    Int.negSucc 4170572, Int.ofNat 15457116, Int.negSucc 16457629, Int.ofNat 9785941, Int.ofNat 2076814, Int.negSucc 12349901, Int.ofNat 12110032, Int.negSucc 5424344,
    Int.negSucc 3459304, Int.ofNat 10052653, Int.negSucc 7199337, Int.negSucc 591462, Int.ofNat 5755816, Int.negSucc 4565630, Int.ofNat 128799, Int.ofNat 2537957,
    Int.negSucc 1968558, Int.ofNat 163117, Int.ofNat 803611, Int.negSucc 636292, Int.ofNat 113374, Int.ofNat 166634, Int.negSucc 156078, Int.ofNat 50938,
    Int.ofNat 14782, Int.negSucc 25523, Int.ofNat 13486, Int.negSucc 2587, Int.negSucc 1548, Int.ofNat 1673, Int.negSucc 823, Int.ofNat 232,
    Int.negSucc 6, Int.negSucc 35, Int.ofNat 24, Int.negSucc 11, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 32319192, Int.ofNat 62432854, Int.negSucc 58298210, Int.ofNat 50247238, Int.negSucc 41200979, Int.ofNat 29575850, Int.negSucc 18493104, Int.ofNat 6574811,
    Int.ofNat 3298829, Int.negSucc 12525329, Int.ofNat 19007399, Int.negSucc 24142564, Int.ofNat 26880193, Int.negSucc 28036052, Int.ofNat 27475896, Int.negSucc 24786963,
    Int.ofNat 20841034, Int.negSucc 14176981, Int.ofNat 7015284, Int.ofNat 2308099, Int.negSucc 10562692, Int.ofNat 18723305, Int.negSucc 23917246, Int.ofNat 25857899,
    Int.negSucc 23908412, Int.ofNat 16908166, Int.negSucc 7647530, Int.negSucc 4480582, Int.ofNat 14620937, Int.negSucc 21801401, Int.ofNat 23372250, Int.negSucc 17821967,
    Int.ofNat 8226799, Int.ofNat 4926872, Int.negSucc 15400835, Int.ofNat 20249350, Int.negSucc 18126566, Int.ofNat 7753582, Int.ofNat 4252645, Int.negSucc 14248620,
    Int.ofNat 17507207, Int.negSucc 11071995, Int.ofNat 693598, Int.ofNat 9339265, Int.negSucc 13892468, Int.ofNat 8763767, Int.negSucc 220344, Int.negSucc 7153000,
    Int.ofNat 9460580, Int.negSucc 4088302, Int.negSucc 2610390, Int.ofNat 5687666, Int.negSucc 3509312, Int.negSucc 625088, Int.ofNat 2660433, Int.negSucc 1782235,
    Int.negSucc 17918, Int.ofNat 887573, Int.negSucc 647934, Int.ofNat 91419, Int.ofNat 194267, Int.negSucc 173266, Int.ofNat 54599, Int.ofNat 18731,
    Int.negSucc 30237, Int.ofNat 15900, Int.negSucc 2956, Int.negSucc 1986, Int.ofNat 2106, Int.negSucc 1036, Int.ofNat 287, Int.negSucc 0,
    Int.negSucc 51, Int.ofNat 35, Int.negSucc 16, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2618403, Int.ofNat 5820316, Int.negSucc 6672915, Int.ofNat 8541855, Int.negSucc 10298196, Int.ofNat 12694099, Int.negSucc 14370870, Int.ofNat 16273191,
    Int.negSucc 16872123, Int.ofNat 17438587, Int.negSucc 16349684, Int.ofNat 15175998, Int.negSucc 12290538, Int.ofNat 9357330, Int.negSucc 4970593, Int.ofNat 622473,
    Int.ofNat 4424734, Int.negSucc 9130302, Int.ofNat 13148259, Int.negSucc 16245821, Int.ofNat 17041214, Int.negSucc 16397283, Int.ofNat 12653080, Int.negSucc 7643566,
    Int.ofNat 705538, Int.ofNat 6163086, Int.negSucc 11769787, Int.ofNat 15345630, Int.negSucc 14670676, Int.ofNat 11210341, Int.negSucc 4166337, Int.negSucc 3645089,
    Int.ofNat 10060163, Int.negSucc 13753197, Int.ofNat 11891218, Int.negSucc 6529889, Int.negSucc 1355903, Int.ofNat 8746456, Int.negSucc 11292857, Int.ofNat 9592024,
    Int.negSucc 3112163, Int.negSucc 4697325, Int.ofNat 8692607, Int.negSucc 8562401, Int.ofNat 3566195, Int.ofNat 3647658, Int.negSucc 6712848, Int.ofNat 5946011,
    Int.negSucc 1684627, Int.negSucc 3972742, Int.ofNat 5016986, Int.negSucc 2204357, Int.negSucc 1325278, Int.ofNat 2607997, Int.negSucc 1461034, Int.negSucc 232632,
    Int.ofNat 938494, Int.negSucc 620284, Int.ofNat 53290, Int.ofNat 219747, Int.negSucc 184042, Int.ofNat 54728, Int.ofNat 23308, Int.negSucc 34572,
    Int.ofNat 17986, Int.negSucc 3201, Int.negSucc 2455, Int.ofNat 2552, Int.negSucc 1258, Int.ofNat 346, Int.ofNat 6, Int.negSucc 68,
    Int.ofNat 47, Int.negSucc 21, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_ccc3_p8 : List (List Int) := [
  [
    Int.ofNat 286087, Int.negSucc 169760, Int.ofNat 250432, Int.ofNat 501426, Int.negSucc 836600, Int.ofNat 2049771, Int.negSucc 2928607, Int.ofNat 4655425,
    Int.negSucc 6080066, Int.ofNat 8148691, Int.negSucc 9863720, Int.ofNat 11795302, Int.negSucc 13260975, Int.ofNat 14319023, Int.negSucc 14797417, Int.ofNat 14169308,
    Int.negSucc 12937221, Int.ofNat 10102261, Int.negSucc 6879533, Int.ofNat 2189901, Int.ofNat 2286379, Int.negSucc 7134183, Int.ofNat 10863247, Int.negSucc 13152955,
    Int.ofNat 13621879, Int.negSucc 11263073, Int.ofNat 7403098, Int.negSucc 1318532, Int.negSucc 4531628, Int.ofNat 9629378, Int.negSucc 12372964, Int.ofNat 11365326,
    Int.negSucc 7771533, Int.ofNat 1198483, Int.ofNat 5218591, Int.negSucc 9717259, Int.ofNat 11017772, Int.negSucc 7359777, Int.ofNat 1557716, Int.ofNat 4914900,
    Int.negSucc 9088950, Int.ofNat 8147486, Int.negSucc 3980244, Int.negSucc 2021666, Int.ofNat 6755419, Int.negSucc 6457222, Int.ofNat 3230044, Int.ofNat 1460224,
    Int.negSucc 4859797, Int.ofNat 3831788, Int.negSucc 854595, Int.negSucc 1838173, Int.ofNat 2360460, Int.negSucc 1040568, Int.negSucc 448489, Int.ofNat 943884,
    Int.negSucc 552964, Int.ofNat 1851, Int.ofNat 240400, Int.negSucc 186696, Int.ofNat 50672, Int.ofNat 28417, Int.negSucc 38195, Int.ofNat 19502,
    Int.negSucc 3240, Int.negSucc 2949, Int.ofNat 2986, Int.negSucc 1471, Int.ofNat 402, Int.ofNat 14, Int.negSucc 87, Int.ofNat 59,
    Int.negSucc 27, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 4159469, Int.negSucc 8601503, Int.ofNat 8603617, Int.negSucc 9172517, Int.ofNat 9409042, Int.negSucc 10204118, Int.ofNat 10552710, Int.negSucc 11409548,
    Int.ofNat 11640495, Int.negSucc 12254942, Int.ofNat 12028487, Int.negSucc 11976229, Int.ofNat 10915140, Int.negSucc 9767923, Int.ofNat 7629703, Int.negSucc 5190737,
    Int.ofNat 2128068, Int.ofNat 1248701, Int.negSucc 4446229, Int.ofNat 7637049, Int.negSucc 9584002, Int.ofNat 10927380, Int.negSucc 10269092, Int.ofNat 8520493,
    Int.negSucc 5103225, Int.ofNat 807010, Int.ofNat 3415821, Int.negSucc 7366503, Int.ofNat 9075842, Int.negSucc 9166125, Int.ofNat 6546932, Int.negSucc 2280592,
    Int.negSucc 2268065, Int.ofNat 6522344, Int.negSucc 7908223, Int.ofNat 6936232, Int.negSucc 3446634, Int.negSucc 1600419, Int.ofNat 5049283, Int.negSucc 6762353,
    Int.ofNat 5121067, Int.negSucc 891632, Int.negSucc 2742205, Int.ofNat 5200925, Int.negSucc 4604508, Int.ofNat 857862, Int.ofNat 1987597, Int.negSucc 3728416,
    Int.ofNat 3035837, Int.ofNat 320695, Int.negSucc 2068738, Int.ofNat 1935607, Int.negSucc 576302, Int.negSucc 629046, Int.ofNat 895808, Int.negSucc 451380,
    Int.negSucc 56961, Int.ofNat 253236, Int.negSucc 180267, Int.ofNat 42368, Int.ofNat 33776, Int.negSucc 40779, Int.ofNat 20244, Int.negSucc 3008,
    Int.negSucc 3457, Int.ofNat 3378, Int.negSucc 1658, Int.ofNat 449, Int.ofNat 24, Int.negSucc 107, Int.ofNat 73, Int.negSucc 34,
    Int.ofNat 12, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1535585, Int.ofNat 2884664, Int.negSucc 2867084, Int.ofNat 2477855, Int.negSucc 2239401, Int.ofNat 1638300, Int.negSucc 1153808, Int.ofNat 339022,
    Int.ofNat 401742, Int.negSucc 1390307, Int.ofNat 2339952, Int.negSucc 3373858, Int.ofNat 4374742, Int.negSucc 5200023, Int.ofNat 5952453, Int.negSucc 6205795,
    Int.ofNat 6309238, Int.negSucc 5640596, Int.ofNat 4763271, Int.negSucc 3087325, Int.ofNat 1263041, Int.ofNat 950551, Int.negSucc 3050449, Int.ofNat 4713201,
    Int.negSucc 5862958, Int.ofNat 5762884, Int.negSucc 4917124, Int.ofNat 2777884, Int.negSucc 221960, Int.negSucc 2466779, Int.ofNat 4670043, Int.negSucc 5392093,
    Int.ofNat 4915732, Int.negSucc 2695439, Int.negSucc 220474, Int.ofNat 2944178, Int.negSucc 4820439, Int.ofNat 4509364, Int.negSucc 2699994, Int.negSucc 211896,
    Int.ofNat 3061454, Int.negSucc 4058630, Int.ofNat 3333561, Int.negSucc 1010209, Int.negSucc 1841067, Int.ofNat 3052310, Int.negSucc 2701673, Int.ofNat 920921,
    Int.ofNat 1287281, Int.negSucc 1987881, Int.ofNat 1390082, Int.negSucc 133091, Int.negSucc 742794, Int.ofNat 794057, Int.negSucc 326395, Int.negSucc 115141,
    Int.ofNat 255559, Int.negSucc 164784, Int.ofNat 30419, Int.ofNat 38914, Int.negSucc 42041, Int.ofNat 20076, Int.negSucc 2475, Int.negSucc 3958,
    Int.ofNat 3703, Int.negSucc 1803, Int.ofNat 481, Int.ofNat 37, Int.negSucc 126, Int.ofNat 86, Int.negSucc 40, Int.ofNat 15,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1677306, Int.ofNat 3604968, Int.negSucc 3623432, Int.ofNat 4140942, Int.negSucc 4397938, Int.ofNat 5141772, Int.negSucc 5565516, Int.ofNat 6432919,
    Int.negSucc 6889292, Int.ofNat 7686936, Int.negSucc 7962309, Int.ofNat 8395073, Int.negSucc 8210608, Int.ofNat 7926161, Int.negSucc 7018938, Int.ofNat 5747636,
    Int.negSucc 4037328, Int.ofNat 1827716, Int.ofNat 375718, Int.negSucc 2926563, Int.ofNat 4826191, Int.negSucc 6580766, Int.ofNat 7134114, Int.negSucc 6920131,
    Int.ofNat 5524249, Int.negSucc 3105339, Int.ofNat 395293, Int.ofNat 2766125, Int.negSucc 4851371, Int.ofNat 6168745, Int.negSucc 5751646, Int.ofNat 3798390,
    Int.negSucc 1143910, Int.negSucc 2205141, Int.ofNat 4296749, Int.negSucc 5122622, Int.ofNat 4193808, Int.negSucc 1379997, Int.negSucc 1254840, Int.ofNat 3640835,
    Int.negSucc 4203638, Int.ofNat 2515610, Int.negSucc 351717, Int.negSucc 2148823, Int.ofNat 3316228, Int.negSucc 1979522, Int.ofNat 476384, Int.ofNat 1379868,
    Int.negSucc 2218364, Int.ofNat 807697, Int.ofNat 228887, Int.negSucc 771208, Int.ofNat 647658, Int.negSucc 192766, Int.negSucc 164221, Int.ofNat 245667,
    Int.negSucc 141386, Int.ofNat 16038, Int.ofNat 43234, Int.negSucc 41785, Int.ofNat 18960, Int.negSucc 1652, Int.negSucc 4426, Int.ofNat 3935,
    Int.negSucc 1892, Int.ofNat 493, Int.ofNat 54, Int.negSucc 145, Int.ofNat 98, Int.negSucc 46, Int.ofNat 17, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1337581, Int.negSucc 2679090, Int.ofNat 2684291, Int.negSucc 2697403, Int.ofNat 2691527, Int.negSucc 2693643, Int.ofNat 2636704, Int.negSucc 2588101,
    Int.ofNat 2423969, Int.negSucc 2270704, Int.ofNat 1939992, Int.negSucc 1630279, Int.ofNat 1099076, Int.negSucc 616018, Int.negSucc 78908, Int.ofNat 672207,
    Int.negSucc 1378276, Int.ofNat 1905494, Int.negSucc 2351867, Int.ofNat 2550117, Int.negSucc 2445322, Int.ofNat 2098357, Int.negSucc 1345981, Int.ofNat 502584,
    Int.ofNat 572841, Int.negSucc 1455373, Int.ofNat 2131456, Int.negSucc 2372192, Int.ofNat 2019992, Int.negSucc 1300751, Int.ofNat 116911, Int.ofNat 979343,
    Int.negSucc 1833334, Int.ofNat 2142570, Int.negSucc 1650233, Int.ofNat 735763, Int.ofNat 523917, Int.negSucc 1520874, Int.ofNat 1799348, Int.negSucc 1451298,
    Int.ofNat 358033, Int.ofNat 801518, Int.negSucc 1427035, Int.ofNat 1440912, Int.negSucc 608303, Int.negSucc 506299, Int.ofNat 1060971, Int.negSucc 1101543,
    Int.ofNat 445968, Int.ofNat 467799, Int.negSucc 713460, Int.ofNat 473934, Int.negSucc 66534, Int.negSucc 197099, Int.ofNat 223446, Int.negSucc 112247,
    Int.ofNat 859, Int.ofNat 46116, Int.negSucc 39940, Int.ofNat 16960, Int.negSucc 599, Int.negSucc 4824, Int.ofNat 4055, Int.negSucc 1914,
    Int.ofNat 481, Int.ofNat 75, Int.negSucc 162, Int.ofNat 109, Int.negSucc 52, Int.ofNat 20, Int.negSucc 6, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 393904, Int.negSucc 934479, Int.ofNat 939274, Int.negSucc 1236498, Int.ofNat 1383729, Int.negSucc 1816449, Int.ofNat 2081507, Int.negSucc 2607050,
    Int.ofNat 2936387, Int.negSucc 3465946, Int.ofNat 3762305, Int.negSucc 4148112, Int.ofNat 4267238, Int.negSucc 4314818, Int.ofNat 4092968, Int.negSucc 3622112,
    Int.ofNat 2951066, Int.negSucc 1915132, Int.ofNat 856471, Int.ofNat 517522, Int.negSucc 1640266, Int.ofNat 2801872, Int.negSucc 3449746, Int.ofNat 3716908,
    Int.negSucc 3418847, Int.ofNat 2456993, Int.negSucc 1252523, Int.negSucc 424896, Int.ofNat 1748395, Int.negSucc 2842824, Int.ofNat 3176015, Int.negSucc 2620560,
    Int.ofNat 1579551, Int.ofNat 142466, Int.negSucc 1527615, Int.ofNat 2460780, Int.negSucc 2606814, Int.ofNat 1561307, Int.negSucc 302044, Int.negSucc 1211313,
    Int.ofNat 2104244, Int.negSucc 1797200, Int.ofNat 1019107, Int.ofNat 342468, Int.negSucc 1441041, Int.ofNat 1293543, Int.negSucc 893298, Int.negSucc 68077,
    Int.ofNat 892322, Int.negSucc 586238, Int.ofNat 295127, Int.ofNat 38046, Int.negSucc 209587, Int.ofNat 190632, Int.negSucc 80294, Int.negSucc 13339,
    Int.ofNat 47055, Int.negSucc 36587, Int.ofNat 14247, Int.ofNat 586, Int.negSucc 5114, Int.ofNat 4049, Int.negSucc 1865, Int.ofNat 444,
    Int.ofNat 98, Int.negSucc 177, Int.ofNat 117, Int.negSucc 56, Int.ofNat 22, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 910931, Int.ofNat 1913694, Int.negSucc 1919777, Int.ofNat 2109164, Int.negSucc 2197240, Int.ofNat 2464921, Int.negSucc 2599518, Int.ofNat 2899429,
    Int.negSucc 3019229, Int.ofNat 3269880, Int.negSucc 3285308, Int.ofNat 3370221, Int.negSucc 3176098, Int.ofNat 2967747, Int.negSucc 2482939, Int.ofNat 1902474,
    Int.negSucc 1138099, Int.ofNat 244334, Int.ofNat 626217, Int.negSucc 1565314, Int.ofNat 2200370, Int.negSucc 2743760, Int.ofNat 2769670, Int.negSucc 2526637,
    Int.ofNat 1819855, Int.negSucc 808624, Int.negSucc 252140, Int.ofNat 1393193, Int.negSucc 2028128, Int.ofNat 2359843, Int.negSucc 1997972, Int.ofNat 1146810,
    Int.negSucc 112920, Int.negSucc 1086045, Int.ofNat 1695220, Int.negSucc 1849927, Int.ofNat 1358052, Int.negSucc 259984, Int.negSucc 626441, Int.ofNat 1406473,
    Int.negSucc 1453248, Int.ofNat 740816, Int.ofNat 3854, Int.negSucc 858084, Int.ofNat 1157662, Int.negSucc 558220, Int.ofNat 94285, Int.ofNat 526089,
    Int.negSucc 744126, Int.ofNat 133524, Int.ofNat 111248, Int.negSucc 201261, Int.ofNat 150633, Int.negSucc 48762, Int.negSucc 24964, Int.ofNat 45772,
    Int.negSucc 31968, Int.ofNat 11071, Int.ofNat 1782, Int.negSucc 5262, Int.ofNat 3915, Int.negSucc 1748, Int.ofNat 385, Int.ofNat 123,
    Int.negSucc 188, Int.ofNat 123, Int.negSucc 59, Int.ofNat 23, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 273875, Int.negSucc 528486, Int.ofNat 530926, Int.negSucc 495174, Int.ofNat 476824, Int.negSucc 421820, Int.ofNat 375851, Int.negSucc 297598,
    Int.ofNat 216864, Int.negSucc 113726, Int.negSucc 4210, Int.ofNat 125989, Int.negSucc 271378, Int.ofNat 391418, Int.negSucc 534664, Int.ofNat 615393,
    Int.negSucc 705423, Int.ofNat 699253, Int.negSucc 677343, Int.ofNat 550738, Int.negSucc 386045, Int.ofNat 157374, Int.ofNat 106301, Int.negSucc 339596,
    Int.ofNat 564636, Int.negSucc 653146, Int.ofNat 669430, Int.negSucc 518247, Int.ofNat 271241, Int.ofNat 32192, Int.negSucc 359134, Int.ofNat 548580,
    Int.negSucc 630525, Int.ofNat 497033, Int.negSucc 214722, Int.negSucc 107897, Int.ofNat 429396, Int.negSucc 542345, Int.ofNat 466760, Int.negSucc 218099,
    Int.negSucc 147053, Int.ofNat 384985, Int.negSucc 453467, Int.ofNat 318758, Int.ofNat 1312, Int.negSucc 246805, Int.ofNat 340429, Int.negSucc 268065,
    Int.ofNat 29894, Int.ofNat 149507, Int.negSucc 175373, Int.ofNat 107916, Int.negSucc 20653, Int.negSucc 32880, Int.ofNat 42297, Int.negSucc 26466,
    Int.ofNat 7726, Int.ofNat 2859, Int.negSucc 5241, Int.ofNat 3661, Int.negSucc 1572, Int.ofNat 309, Int.ofNat 148, Int.negSucc 196,
    Int.ofNat 125, Int.negSucc 60, Int.ofNat 23, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_ccc3_p9 : List (List Int) := [
  [
    Int.ofNat 323837, Int.negSucc 710280, Int.ofNat 711193, Int.negSucc 836880, Int.ofNat 895108, Int.negSucc 1075050, Int.ofNat 1175549, Int.negSucc 1387141,
    Int.ofNat 1501140, Int.negSucc 1701205, Int.ofNat 1781940, Int.negSucc 1903709, Int.ofNat 1888776, Int.negSucc 1851086, Int.ofNat 1679108, Int.negSucc 1416686,
    Int.ofNat 1062681, Int.negSucc 578081, Int.ofNat 98779, Int.ofNat 485101, Int.negSucc 927139, Int.ofNat 1363628, Int.negSucc 1544204, Int.ofNat 1565004,
    Int.negSucc 1334866, Int.ofNat 856002, Int.negSucc 308873, Int.negSucc 392958, Int.ofNat 884377, Int.negSucc 1259931, Int.ofNat 1285030, Int.negSucc 966542,
    Int.ofNat 487239, Int.ofNat 227605, Int.negSucc 727205, Int.ofNat 1027647, Int.negSucc 995136, Int.ofNat 504947, Int.negSucc 9588, Int.negSucc 564991,
    Int.ofNat 839822, Int.negSucc 639228, Int.ofNat 323691, Int.ofNat 204564, Int.negSucc 578334, Int.ofNat 435490, Int.negSucc 293762, Int.negSucc 63952,
    Int.ofNat 337136, Int.negSucc 137883, Int.ofNat 67135, Int.ofNat 1749, Int.negSucc 36591, Int.ofNat 36970, Int.negSucc 20551, Int.ofNat 4513,
    Int.ofNat 3709, Int.negSucc 5044, Int.ofNat 3304, Int.negSucc 1352, Int.ofNat 221, Int.ofNat 171, Int.negSucc 198, Int.ofNat 125,
    Int.negSucc 59, Int.ofNat 23, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 371175, Int.ofNat 781665, Int.negSucc 783539, Int.ofNat 863888, Int.negSucc 900354, Int.ofNat 1013738, Int.negSucc 1070119, Int.ofNat 1197411,
    Int.negSucc 1248378, Int.ofNat 1355764, Int.negSucc 1364376, Int.ofNat 1403555, Int.negSucc 1326500, Int.ofNat 1244565, Int.negSucc 1048391, Int.ofNat 812322,
    Int.negSucc 501136, Int.ofNat 134135, Int.ofNat 222258, Int.negSucc 611675, Int.ofNat 875687, Int.negSucc 1108091, Int.ofNat 1129117, Int.negSucc 1043741,
    Int.ofNat 770134, Int.negSucc 368657, Int.negSucc 53143, Int.ofNat 520271, Int.negSucc 784905, Int.ofNat 940495, Int.negSucc 818944, Int.ofNat 498911,
    Int.negSucc 103365, Int.negSucc 380309, Int.ofNat 636118, Int.negSucc 729257, Int.ofNat 570965, Int.negSucc 154944, Int.negSucc 182505, Int.ofNat 514232,
    Int.negSucc 569040, Int.ofNat 320591, Int.negSucc 60763, Int.negSucc 282258, Int.ofNat 430571, Int.negSucc 219797, Int.ofNat 85396, Int.ofNat 153838,
    Int.negSucc 260273, Int.ofNat 32231, Int.ofNat 17211, Int.negSucc 36276, Int.ofNat 30384, Int.negSucc 14718, Int.ofNat 1689, Int.ofNat 4255,
    Int.negSucc 4678, Int.ofNat 2871, Int.negSucc 1106, Int.ofNat 131, Int.ofNat 190, Int.negSucc 196, Int.ofNat 121, Int.negSucc 57,
    Int.ofNat 23, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 122475, Int.negSucc 247967, Int.ofNat 249168, Int.negSucc 256496, Int.ofNat 259845, Int.negSucc 269511, Int.ofNat 270867, Int.negSucc 278610,
    Int.ofNat 271806, Int.negSucc 271139, Int.ofNat 248839, Int.negSucc 232197, Int.ofNat 188407, Int.negSucc 150199, Int.ofNat 84840, Int.negSucc 26516,
    Int.negSucc 49159, Int.ofNat 113971, Int.negSucc 175108, Int.ofNat 220207, Int.negSucc 235346, Int.ofNat 232150, Int.negSucc 182858, Int.ofNat 121869,
    Int.negSucc 26905, Int.negSucc 62132, Int.ofNat 141694, Int.negSucc 195667, Int.ofNat 193898, Int.negSucc 163002, Int.ofNat 75962, Int.ofNat 17386,
    Int.negSucc 104416, Int.ofNat 165087, Int.negSucc 154854, Int.ofNat 110162, Int.negSucc 18846, Int.negSucc 77347, Int.ofNat 121924, Int.negSucc 135154,
    Int.ofNat 73340, Int.ofNat 16816, Int.negSucc 75076, Int.ofNat 112661, Int.negSucc 76739, Int.negSucc 9726, Int.ofNat 47795, Int.negSucc 79213,
    Int.ofNat 52157, Int.ofNat 25645, Int.negSucc 32685, Int.ofNat 23266, Int.negSucc 9413, Int.negSucc 559, Int.ofNat 4467, Int.negSucc 4171,
    Int.ofNat 2394, Int.negSucc 854, Int.ofNat 44, Int.ofNat 202, Int.negSucc 189, Int.ofNat 114, Int.negSucc 54, Int.ofNat 21,
    Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 74208, Int.negSucc 162900, Int.ofNat 162614, Int.negSucc 191143, Int.ofNat 203695, Int.negSucc 244211, Int.ofNat 266257, Int.negSucc 313604,
    Int.ofNat 338746, Int.negSucc 383190, Int.ofNat 401056, Int.negSucc 427661, Int.ofNat 424441, Int.negSucc 415178, Int.ofNat 377301, Int.negSucc 317811,
    Int.ofNat 239701, Int.negSucc 130788, Int.ofNat 24776, Int.ofNat 106068, Int.negSucc 204450, Int.ofNat 302409, Int.negSucc 343958, Int.ofNat 349491,
    Int.negSucc 300908, Int.ofNat 195118, Int.negSucc 75624, Int.negSucc 80821, Int.ofNat 190888, Int.negSucc 276659, Int.ofNat 286736, Int.negSucc 219117,
    Int.ofNat 117039, Int.ofNat 40985, Int.negSucc 153414, Int.ofNat 223852, Int.negSucc 223805, Int.ofNat 119720, Int.negSucc 13371, Int.negSucc 115084,
    Int.ofNat 182402, Int.negSucc 144360, Int.ofNat 81160, Int.ofNat 33586, Int.negSucc 121033, Int.ofNat 95324, Int.negSucc 71286, Int.negSucc 3681,
    Int.ofNat 66811, Int.negSucc 26926, Int.ofNat 16344, Int.negSucc 4970, Int.negSucc 2142, Int.ofNat 4361, Int.negSucc 3567, Int.ofNat 1907,
    Int.negSucc 611, Int.negSucc 30, Int.ofNat 207, Int.negSucc 178, Int.ofNat 105, Int.negSucc 49, Int.ofNat 20, Int.negSucc 6,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 116414, Int.ofNat 246564, Int.negSucc 246764, Int.ofNat 274342, Int.negSucc 286423, Int.ofNat 325224, Int.negSucc 344543, Int.ofNat 388315,
    Int.negSucc 406756, Int.ofNat 444392, Int.negSucc 449966, Int.ofNat 465479, Int.negSucc 443874, Int.ofNat 419519, Int.negSucc 359190, Int.ofNat 283397,
    Int.negSucc 184463, Int.ofNat 63784, Int.ofNat 52633, Int.negSucc 183602, Int.ofNat 273946, Int.negSucc 356409, Int.ofNat 371145, Int.negSucc 350408,
    Int.ofNat 269262, Int.negSucc 141706, Int.ofNat 6668, Int.ofNat 149703, Int.negSucc 242957, Int.ofNat 304012, Int.negSucc 277018, Int.ofNat 181191,
    Int.negSucc 58703, Int.negSucc 101562, Int.ofNat 193475, Int.negSucc 236325, Int.ofNat 199961, Int.negSucc 72103, Int.negSucc 36086, Int.ofNat 152167,
    Int.negSucc 185365, Int.ofNat 117028, Int.negSucc 41011, Int.negSucc 72569, Int.ofNat 133309, Int.negSucc 76444, Int.ofNat 43238, Int.ofNat 33268,
    Int.negSucc 76381, Int.ofNat 10222, Int.negSucc 1577, Int.negSucc 3061, Int.ofNat 3991, Int.negSucc 2916, Int.ofNat 1442, Int.negSucc 395,
    Int.negSucc 90, Int.ofNat 204, Int.negSucc 163, Int.ofNat 94, Int.negSucc 44, Int.ofNat 17, Int.negSucc 6, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 71630, Int.negSucc 149933, Int.ofNat 150210, Int.negSucc 163807, Int.ofNat 169777, Int.negSucc 188810, Int.ofNat 197724, Int.negSucc 218707,
    Int.ofNat 225939, Int.negSucc 242855, Int.ofNat 241858, Int.negSucc 246329, Int.ofNat 229738, Int.negSucc 212912, Int.ofNat 175548, Int.negSucc 132451,
    Int.ofNat 76153, Int.negSucc 11836, Int.negSucc 50029, Int.ofNat 115993, Int.negSucc 159025, Int.ofNat 195856, Int.negSucc 195055, Int.ofNat 176727,
    Int.negSucc 125944, Int.ofNat 55258, Int.ofNat 17378, Int.negSucc 96014, Int.ofNat 137754, Int.negSucc 161133, Int.ofNat 136326, Int.negSucc 79807,
    Int.ofNat 12160, Int.ofNat 69105, Int.negSucc 109016, Int.ofNat 122477, Int.negSucc 93368, Int.ofNat 22038, Int.ofNat 32607, Int.negSucc 87450,
    Int.ofNat 93844, Int.negSucc 50512, Int.ofNat 8880, Int.ofNat 47945, Int.negSucc 70335, Int.ofNat 32207, Int.negSucc 13569, Int.negSucc 25376,
    Int.ofNat 40833, Int.ofNat 733, Int.negSucc 3394, Int.ofNat 3436, Int.negSucc 2268, Int.ofNat 1023, Int.negSucc 214, Int.negSucc 132,
    Int.ofNat 194, Int.negSucc 145, Int.ofNat 82, Int.negSucc 38, Int.ofNat 15, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 20163, Int.ofNat 41518, Int.negSucc 41704, Int.ofNat 44285, Int.negSucc 45488, Int.ofNat 49090, Int.negSucc 50563, Int.ofNat 54336,
    Int.negSucc 54893, Int.ofNat 57437, Int.negSucc 55514, Int.ofNat 54988, Int.negSucc 49015, Int.ofNat 43662, Int.negSucc 32879, Int.ofNat 22062,
    Int.negSucc 7666, Int.negSucc 6817, Int.ofNat 20845, Int.negSucc 34084, Int.ofNat 41635, Int.negSucc 46890, Int.ofNat 42866, Int.negSucc 35582,
    Int.ofNat 20653, Int.negSucc 3512, Int.negSucc 13312, Int.ofNat 29009, Int.negSucc 34880, Int.ofNat 36104, Int.negSucc 25682, Int.ofNat 10460,
    Int.ofNat 6016, Int.negSucc 22552, Int.ofNat 27400, Int.negSucc 26186, Int.ofNat 15004, Int.ofNat 2674, Int.negSucc 13661, Int.ofNat 22898,
    Int.negSucc 18958, Int.ofNat 5831, Int.ofNat 4148, Int.negSucc 15378, Int.ofNat 15645, Int.negSucc 3125, Int.negSucc 1478, Int.ofNat 9562,
    Int.negSucc 9395, Int.negSucc 3276, Int.ofNat 2787, Int.negSucc 1669, Int.ofNat 670, Int.negSucc 74, Int.negSucc 156, Int.ofNat 179,
    Int.negSucc 126, Int.ofNat 69, Int.negSucc 32, Int.ofNat 13, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6609, Int.ofNat 14269, Int.negSucc 14182, Int.ofNat 16177, Int.negSucc 16950, Int.ofNat 19718, Int.negSucc 21094, Int.ofNat 24236,
    Int.negSucc 25739, Int.ofNat 28536, Int.negSucc 29426, Int.ofNat 30821, Int.negSucc 30149, Int.ofNat 28922, Int.negSucc 25814, Int.ofNat 21078,
    Int.negSucc 15276, Int.ofNat 7270, Int.ofNat 216, Int.negSucc 9386, Int.ofNat 15996, Int.negSucc 22437, Int.ofNat 24816, Int.negSucc 24532,
    Int.ofNat 20619, Int.negSucc 12667, Int.ofNat 4112, Int.ofNat 6903, Int.negSucc 14375, Int.ofNat 19938, Int.negSucc 20223, Int.ofNat 14958,
    Int.negSucc 7582, Int.negSucc 3603, Int.ofNat 11369, Int.negSucc 15979, Int.ofNat 15738, Int.negSucc 8162, Int.ofNat 590, Int.ofNat 8335,
    Int.negSucc 13026, Int.ofNat 10196, Int.negSucc 5632, Int.negSucc 2419, Int.ofNat 8663, Int.negSucc 6940, Int.ofNat 5089, Int.ofNat 108,
    Int.negSucc 4693, Int.ofNat 2124, Int.negSucc 1149, Int.ofNat 390, Int.ofNat 24, Int.negSucc 164, Int.ofNat 158, Int.negSucc 106,
    Int.ofNat 57, Int.negSucc 26, Int.ofNat 10, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_ccc3_M : List (List Int) := st_LHA_ccc3_p0 ++ st_LHA_ccc3_p1 ++ st_LHA_ccc3_p2 ++ st_LHA_ccc3_p3 ++ st_LHA_ccc3_p4 ++ st_LHA_ccc3_p5 ++ st_LHA_ccc3_p6 ++ st_LHA_ccc3_p7 ++ st_LHA_ccc3_p8 ++ st_LHA_ccc3_p9
private def st_LHA_ccc3 : List (List Int) × Nat := (st_LHA_ccc3_M, 150888185598779)
private theorem cert_LHA_ccc3_s0 :
    bsCheckConv80Slice (bsPrepC2 false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 0 (st_LHA_ccc3).1 66257941809665 = true := by decide +kernel
private theorem cert_LHA_ccc3_s1 :
    bsCheckConv80Slice (bsPrepC2 false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 16 (st_LHA_ccc3).1 608050804178 = true := by decide +kernel
private theorem cert_LHA_ccc3_s2 :
    bsCheckConv80Slice (bsPrepC2 false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 32 (st_LHA_ccc3).1 18143114298 = true := by decide +kernel
private theorem cert_LHA_ccc3_s3 :
    bsCheckConv80Slice (bsPrepC2 false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 48 (st_LHA_ccc3).1 1112976812 = true := by decide +kernel
private theorem cert_LHA_ccc3_s4 :
    bsCheckConv80Slice (bsPrepC2 false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 64 (st_LHA_ccc3).1 166864276 = true := by decide +kernel
private theorem cert_LHA_ccc3_sj :
    bsCheckConv80Join (bsPrepC2 false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) st_LHA_ccc3 66257941809665 608050804178 18143114298 1112976812 166864276 = true := by decide +kernel

private theorem cert_LHA_ccc3 :
    bTube2DEq (fStageC2Chunk false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_ccc3 = true :=
  cert_fStageC2Chunk_split5 false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs st_LHA_ccc3
    66257941809665 608050804178 18143114298 1112976812 166864276 cert_LHA_ccc3_s0 cert_LHA_ccc3_s1 cert_LHA_ccc3_s2 cert_LHA_ccc3_s3 cert_LHA_ccc3_s4 cert_LHA_ccc3_sj
private def st_LHA_cc0_p0 : List (List Int) := [
  [
    Int.negSucc 74350862881933656934070, Int.ofNat 141306961582152139259544, Int.negSucc 120879420491400533983281, Int.ofNat 92097598038443888345232, Int.negSucc 61032502450189241865088, Int.ofNat 33300529189296915840289, Int.negSucc 12599760632241782643961, Int.ofNat 101752040010718732289,
    Int.ofNat 5233461330709492380341, Int.negSucc 5723595867733162452342, Int.ofNat 3892194968439701158955, Int.negSucc 1676098180402856296282, Int.ofNat 107028090549214967083, Int.ofNat 582081126836837360984, Int.negSucc 625547554997025444396, Int.ofNat 384181260260860922380,
    Int.negSucc 129629908520212583456, Int.negSucc 20289169876083827086, Int.ofNat 64743907787603517876, Int.negSucc 51329649607967711960, Int.ofNat 24545353109060462671, Int.negSucc 6271524944226589130, Int.negSucc 630755309973055415, Int.ofNat 1204829972268113995,
    Int.negSucc 258000681016708035, Int.negSucc 207651736825852466, Int.ofNat 144128947990048241, Int.ofNat 9517456787106583, Int.negSucc 49637071341410101, Int.ofNat 16063923219973927, Int.ofNat 10763632186333894, Int.negSucc 9865362128730868,
    Int.ofNat 53347492044801, Int.ofNat 3481595611263252, Int.negSucc 1325253590613520, Int.negSucc 703910987809563, Int.ofNat 636317730686968, Int.ofNat 66541045857712, Int.negSucc 205475792652346, Int.negSucc 42394057877260,
    Int.ofNat 118700862555723, Int.negSucc 3708443216793, Int.negSucc 76768028415783, Int.ofNat 55263021185728, Int.ofNat 6006917377532, Int.negSucc 23691739706758, Int.ofNat 34473968961658, Int.negSucc 32962546490556,
    Int.negSucc 13292939691582, Int.ofNat 48055960967861, Int.negSucc 37532408802191, Int.negSucc 29728635004241, Int.ofNat 66816866903477, Int.ofNat 1927942262082, Int.negSucc 61908672068071, Int.ofNat 26152031946827,
    Int.ofNat 45396687357058, Int.negSucc 49705877573354, Int.negSucc 40914664451262, Int.ofNat 59423769592077, Int.ofNat 49726870613459, Int.negSucc 53378521651769, Int.negSucc 65482330032642, Int.ofNat 29320628392545,
    Int.ofNat 74632011959223, Int.ofNat 9977086715130, Int.negSucc 62011794013248, Int.negSucc 56124193499547, Int.negSucc 457563594108, Int.ofNat 41886977577553, Int.ofNat 44884909642119, Int.ofNat 21953804313277,
    Int.negSucc 805250090918, Int.negSucc 11560346226026, Int.negSucc 12298273874565, Int.negSucc 8526289700230, Int.negSucc 4671252185787, Int.negSucc 2132059234044, Int.negSucc 834984623833, Int.negSucc 287591587285
],
  [
    Int.ofNat 100789347811692579565037, Int.negSucc 191518019740297902278546, Int.ofNat 163714753283760568671767, Int.negSucc 124509705354044723757986, Int.ofNat 82147427818692632165923, Int.negSucc 44282585203566229013764, Int.ofNat 15991220224654883726985, Int.ofNat 1074086626763739736042,
    Int.negSucc 8283562528119649400669, Int.ofNat 8782385559972215964708, Int.negSucc 6037062913417851282560, Int.ofNat 2742355408719537834079, Int.negSucc 362674929374398217477, Int.negSucc 745698430375514417054, Int.ofNat 893044111987300114976, Int.negSucc 587409104699648740279,
    Int.ofNat 227197701640280853771, Int.ofNat 998893817687020177, Int.negSucc 80356826328841528901, Int.ofNat 71133635534839147275, Int.negSucc 36335541931139157809, Int.ofNat 10070666270995911375, Int.ofNat 751655357157756093, Int.negSucc 2026121012303956683,
    Int.ofNat 591414551424156878, Int.ofNat 285737823547918640, Int.negSucc 282753366446952846, Int.ofNat 29622940774809502, Int.ofNat 80445725608021452, Int.negSucc 46110884090009968, Int.negSucc 7792196333092941, Int.ofNat 20605334256745302,
    Int.negSucc 6667426045052827, Int.negSucc 4863222365819125, Int.ofNat 5029976175181576, Int.negSucc 457427835524972, Int.negSucc 1966524135687624, Int.ofNat 1289807660409914, Int.ofNat 161174057289226, Int.negSucc 771425925996362,
    Int.ofNat 456689351043985, Int.ofNat 73243322613241, Int.negSucc 328798429020306, Int.ofNat 256824386327491, Int.negSucc 1168632618515, Int.negSucc 168463156910962, Int.ofNat 175392369284606, Int.negSucc 37349567596281,
    Int.negSucc 128895934461312, Int.ofNat 135635350789569, Int.negSucc 21061705250955, Int.negSucc 120878303362885, Int.ofNat 129273680168033, Int.ofNat 54170119745376, Int.negSucc 148581760736666, Int.ofNat 26061929253285,
    Int.ofNat 122516402062899, Int.negSucc 95147036397316, Int.negSucc 106226598979995, Int.ofNat 127468102885099, Int.ofNat 111771438547749, Int.negSucc 118872510721792, Int.negSucc 133161786119367, Int.ofNat 67987869375063,
    Int.ofNat 146322817872784, Int.ofNat 15781788549989, Int.negSucc 120977910795882, Int.negSucc 112522918540492, Int.negSucc 1490764014481, Int.ofNat 85470048327994, Int.ofNat 89106833594446, Int.ofNat 43440495048702,
    Int.negSucc 1516314537046, Int.negSucc 23429009291462, Int.negSucc 24482493373733, Int.negSucc 17015031844138, Int.negSucc 9313166257261, Int.negSucc 4226036817107, Int.negSucc 1665932065722, Int.negSucc 566987265609
],
  [
    Int.ofNat 18762789919968798635560, Int.negSucc 35483608654581089194696, Int.ofNat 29926246401196279551081, Int.negSucc 22336862854476065016226, Int.ofNat 14551768243774046693343, Int.negSucc 8117367552759237216932, Int.ofNat 3842931900492018471817, Int.negSucc 1706910446265854161109,
    Int.ofNat 1093259242623892375649, Int.negSucc 1190547202452354665996, Int.ofNat 1348203922084122599788, Int.negSucc 1252184275443502226106, Int.ofNat 900656532290280451364, Int.negSucc 457549158228226662527, Int.ofNat 93698218133212901649, Int.ofNat 106456581170980801211,
    Int.negSucc 154784986589798937928, Int.ofNat 116166242977680430434, Int.negSucc 56841634128984667805, Int.ofNat 14765858371743010181, Int.ofNat 2484957112222317803, Int.negSucc 3990995442672198248, Int.ofNat 876227880965726747, Int.ofNat 962659346147560289,
    Int.negSucc 821091479538895496, Int.ofNat 73408396643693158, Int.ofNat 272993202052110645, Int.negSucc 164672110970562043, Int.negSucc 31008632831945654, Int.ofNat 85874434470188542, Int.negSucc 28773453604780476, Int.negSucc 24925681070387198,
    Int.ofNat 25864824544043541, Int.negSucc 865484129856195, Int.negSucc 12253665343150585, Int.ofNat 6533558116370288, Int.ofNat 2945412975207835, Int.negSucc 4780031508059939, Int.ofNat 770381471983513, Int.ofNat 2115729500757621,
    Int.negSucc 1371173231954358, Int.negSucc 560842457841436, Int.ofNat 1018773665592642, Int.negSucc 84737234440905, Int.negSucc 598457995084865, Int.ofNat 344319319532463, Int.ofNat 264425406386265, Int.negSucc 394374748176228,
    Int.ofNat 1341397442531, Int.ofNat 287270059925967, Int.negSucc 181844535393002, Int.negSucc 130008194605507, Int.ofNat 237783862370437, Int.ofNat 617559582911, Int.negSucc 193152143907811, Int.ofNat 86390407929062,
    Int.ofNat 122295868708621, Int.negSucc 136998605811850, Int.negSucc 85860016297112, Int.ofNat 147366078374894, Int.ofNat 89523662353748, Int.negSucc 123478263060922, Int.negSucc 118369053543155, Int.ofNat 65865196046262,
    Int.ofNat 141250227383758, Int.ofNat 18428851575938, Int.negSucc 123489476135642, Int.negSucc 113643899065614, Int.ofNat 3104419962976, Int.ofNat 85832549075408, Int.ofNat 87955210977697, Int.ofNat 43367497758648,
    Int.negSucc 2703848473323, Int.negSucc 23565580576631, Int.negSucc 24318370217304, Int.negSucc 16988112748593, Int.negSucc 9099675418293, Int.negSucc 4198418655298, Int.negSucc 1610781118124, Int.negSucc 560529272043
],
  [
    Int.negSucc 125596804689771954285168, Int.ofNat 237546511242932903218822, Int.negSucc 200109524993674354308620, Int.ofNat 148134765384413031673385, Int.negSucc 93394156606210988352417, Int.ofNat 46367239095167205196178, Int.negSucc 13372849921561655493836, Int.negSucc 4392622221078643495353,
    Int.ofNat 9881074423683966722123, Int.negSucc 8059476305098033784616, Int.ofNat 3708301057528373967870, Int.negSucc 5195660571451957740, Int.negSucc 1811560964514001029579, Int.ofNat 1944621127546243471978, Int.negSucc 1218099367267142029422, Int.ofNat 400725490265306372266,
    Int.ofNat 108809628221423965226, Int.negSucc 268035136239105246302, Int.ofNat 217153430029541674445, Int.negSucc 110374999461796521747, Int.ofNat 33169740892353375364, Int.negSucc 1324647564592459796, Int.negSucc 3214142252018627151, Int.ofNat 274692468750222925,
    Int.ofNat 1110535918384131522, Int.negSucc 473808683576329058, Int.negSucc 276541709586516556, Int.ofNat 318247546748320754, Int.negSucc 17998651598355676, Int.negSucc 134220539766676363, Int.ofNat 68587608785372507, Int.ofNat 31742677337124835,
    Int.negSucc 47195206091448800, Int.ofNat 5972793451662816, Int.ofNat 20843092657132957, Int.negSucc 12535938540632180, Int.negSucc 5160028421687477, Int.ofNat 9074978895666451, Int.negSucc 1437718812757878, Int.negSucc 4377203727049629,
    Int.ofNat 2915030879877514, Int.ofNat 1048676737382285, Int.negSucc 2169311543556600, Int.ofNat 499877819986464, Int.ofNat 980736652178414, Int.negSucc 747190482778835, Int.negSucc 168007659761362, Int.ofNat 466352493017873,
    Int.negSucc 137139024268568, Int.negSucc 175423108938402, Int.ofNat 124124388910209, Int.ofNat 14550741847724, Int.negSucc 27257287421394, Int.ofNat 33837172777326, Int.negSucc 34586906466558, Int.negSucc 8857778425740,
    Int.ofNat 60001376645640, Int.negSucc 48576141264475, Int.negSucc 83390395040204, Int.ofNat 93375060485963, Int.ofNat 111842386052825, Int.negSucc 105073391412701, Int.negSucc 142297278070055, Int.ofNat 71624204130366,
    Int.ofNat 156316295486867, Int.ofNat 3481171460490, Int.negSucc 128912877369660, Int.negSucc 103552321627662, Int.ofNat 2590178032307, Int.ofNat 86674730634481, Int.ofNat 89821936783327, Int.ofNat 39693442388776,
    Int.negSucc 3097596216621, Int.negSucc 23797967479204, Int.negSucc 24608156938329, Int.negSucc 16385173601920, Int.negSucc 9098649891951, Int.negSucc 3978397548429, Int.negSucc 1593546358301, Int.negSucc 523971714325
],
  [
    Int.ofNat 120420378716985906910245, Int.negSucc 226542876871182290893997, Int.ofNat 187474261626573089224845, Int.negSucc 133701784246461521011061, Int.ofNat 77937895098048933645259, Int.negSucc 31320438791590736970691, Int.ofNat 287376889557019700176, Int.ofNat 14388138565668796621295,
    Int.negSucc 16401622173724223563282, Int.ofNat 11466984870579986044522, Int.negSucc 4855817885306157794915, Int.negSucc 122458975257549417150, Int.ofNat 2398633168147960319477, Int.negSucc 2492209936104030467656, Int.ofNat 1535212570467967065653, Int.negSucc 499850137513065661348,
    Int.negSucc 134016457789977389567, Int.ofNat 329103327913416443660, Int.negSucc 265645820994414727414, Int.ofNat 134670206295380620968, Int.negSucc 40321803491776295980, Int.ofNat 1361220981748161574, Int.ofNat 4296694319226013504, Int.negSucc 704450869136084437,
    Int.negSucc 1136950069523854239, Int.ofNat 537358541524157215, Int.ofNat 285583860452327116, Int.negSucc 339912425075525070, Int.ofNat 14192754247903885, Int.ofNat 147565846432134279, Int.negSucc 70947816008427435, Int.negSucc 38566561114502796,
    Int.ofNat 51748776082303544, Int.negSucc 4331588543436740, Int.negSucc 24136168724737599, Int.ofNat 13291701174905631, Int.ofNat 6443691592815589, Int.negSucc 9956828614520293, Int.ofNat 1065360023475135, Int.ofNat 4910846327465918,
    Int.negSucc 2771052159591612, Int.negSucc 1563255361453447, Int.ofNat 2298978191869542, Int.negSucc 71817018588028, Int.negSucc 1379388191860006, Int.ofNat 699964320628678, Int.ofNat 578063731336658, Int.negSucc 761765730858471,
    Int.negSucc 20326933969389, Int.ofNat 525752686278489, Int.negSucc 283890170731008, Int.negSucc 229141715456695, Int.ofNat 355669418947789, Int.ofNat 6165657433900, Int.negSucc 277324460930296, Int.ofNat 123831907676086,
    Int.ofNat 161419594276173, Int.negSucc 183530393899276, Int.negSucc 89079893003896, Int.ofNat 186820096516113, Int.ofNat 73349318736141, Int.negSucc 151446251663710, Int.negSucc 98565137037954, Int.ofNat 83719091366536,
    Int.ofNat 129333438589324, Int.ofNat 8210217457517, Int.negSucc 125218818867852, Int.negSucc 111551025064778, Int.ofNat 12773163444835, Int.ofNat 90540702366811, Int.ofNat 84450329647878, Int.ofNat 40323380816694,
    Int.negSucc 5533686519052, Int.negSucc 24605899167042, Int.negSucc 23781405320941, Int.negSucc 16534606975758, Int.negSucc 8520298245072, Int.negSucc 3947403708660, Int.negSucc 1463490652844, Int.negSucc 511546381990
],
  [
    Int.negSucc 9716891528944270231426, Int.ofNat 16759718894879212563439, Int.negSucc 9660744743160076181977, Int.ofNat 518312958046571862372, Int.ofNat 7803949381578130250905, Int.negSucc 13060801781897385831918, Int.ofNat 14358553938018051011263, Int.negSucc 12247370761786123680125,
    Int.ofNat 8229291164622931817216, Int.negSucc 3996759613045558550034, Int.ofNat 780473355326199041159, Int.ofNat 945147411972964765432, Int.negSucc 1371952376224646423635, Int.ofNat 1037187013100377713402, Int.negSucc 483949447531385344499, Int.ofNat 54719959898286926133,
    Int.ofNat 144468636192062966511, Int.negSucc 164604635763017154158, Int.ofNat 105833041077238229125, Int.negSucc 44008856622426198871, Int.ofNat 9041898184834644558, Int.ofNat 1761753501093685529, Int.negSucc 1544645280647961865, Int.negSucc 176243750137285526,
    Int.ofNat 473579701468194397, Int.negSucc 8983414092106950, Int.negSucc 233531237075381810, Int.ofNat 110537153283201201, Int.ofNat 60580341893300393, Int.negSucc 83183004624165851, Int.ofNat 11144726539858732, Int.ofNat 35652785959562981,
    Int.negSucc 22997480721550969, Int.negSucc 6944096287208545, Int.ofNat 15316562155576778, Int.negSucc 3786003071397763, Int.negSucc 6422301007411577, Int.ofNat 5262487070351365, Int.ofNat 924100257209357, Int.negSucc 3450253150313910,
    Int.ofNat 1245264454927768, Int.ofNat 1295542816986828, Int.negSucc 1354027413913673, Int.negSucc 11496916576219, Int.ofNat 747113705098638, Int.negSucc 337551253285528, Int.negSucc 225477874841564, Int.ofNat 245540050494865,
    Int.ofNat 5697598228109, Int.negSucc 111302122388036, Int.ofNat 2737398220418, Int.ofNat 40376668959829, Int.ofNat 40660953680991, Int.negSucc 21634652646329, Int.negSucc 54664868206522, Int.ofNat 40911967698045,
    Int.ofNat 48982943660851, Int.negSucc 82255935333747, Int.negSucc 57967445324208, Int.ofNat 114467910428481, Int.ofNat 84928931234256, Int.negSucc 120513474773414, Int.negSucc 122452854252386, Int.ofNat 86289097426602,
    Int.ofNat 148669951145878, Int.negSucc 10722258848489, Int.negSucc 135410555676502, Int.negSucc 96533631663005, Int.ofNat 15073955379400, Int.ofNat 90957648711250, Int.ofNat 86459484197514, Int.ofNat 34949401893463,
    Int.negSucc 6794818763071, Int.negSucc 24817909189536, Int.negSucc 24094108459561, Int.negSucc 15628090338873, Int.negSucc 8404320624817, Int.negSucc 3628974699101, Int.negSucc 1412136304386, Int.negSucc 459918338520
],
  [
    Int.negSucc 82421686369619703029933, Int.ofNat 155225221807651730054785, Int.negSucc 128906669660189106932285, Int.ofNat 92574764994448897856109, Int.negSucc 54710974443333005912557, Int.ofNat 22809850160821210719242, Int.negSucc 1292243768124222196518, Int.negSucc 9179977782163331517049,
    Int.ofNat 10964766455445823431450, Int.negSucc 7847700949214553475107, Int.ofNat 3403446246042968020199, Int.ofNat 53436126073034199062, Int.negSucc 1705301846543168753388, Int.ofNat 1836332493573483079666, Int.negSucc 1192312155711287701600, Int.ofNat 449650929930192649051,
    Int.ofNat 33705526265004438475, Int.negSucc 206843170198145544505, Int.ofNat 183149070980367796118, Int.negSucc 97148099869984326116, Int.ofNat 29294831919565395674, Int.ofNat 456649236670280275, Int.negSucc 4852502569302174375, Int.ofNat 1314715259828345091,
    Int.ofNat 984494811919629709, Int.negSucc 842778350845291812, Int.ofNat 16145448337266377, Int.ofNat 306271764623423844, Int.negSucc 145438979927852130, Int.negSucc 55391121081568606, Int.ofNat 84979367401629446, Int.negSucc 15639799848576653,
    Int.negSucc 29401842940058521, Int.ofNat 20206828629272455, Int.ofNat 4129238947953528, Int.negSucc 11113313628688274, Int.ofNat 2947650279471191, Int.ofNat 4079317604710408, Int.negSucc 3289391587108426, Int.negSucc 627220223238900,
    Int.ofNat 2021463928330027, Int.negSucc 641247335135279, Int.negSucc 767734990105446, Int.ofNat 761046817509941, Int.ofNat 10479138657639, Int.negSucc 391765710006040, Int.ofNat 229175662749856, Int.ofNat 37579445611928,
    Int.negSucc 152783043946319, Int.ofNat 93619870628608, Int.negSucc 12039695575269, Int.negSucc 72036985546604, Int.ofNat 112618109902518, Int.ofNat 6524592764398, Int.negSucc 118230677761638, Int.ofNat 59122346463038,
    Int.ofNat 80582952206256, Int.negSucc 114715558907335, Int.negSucc 59694720116365, Int.ofNat 143969321135520, Int.ofNat 69646580685487, Int.negSucc 141828521591089, Int.negSucc 103932424690653, Int.ofNat 100522597868294,
    Int.ofNat 137204121863257, Int.negSucc 20146928363456, Int.negSucc 136424661250993, Int.negSucc 93140775695232, Int.ofNat 23740791781087, Int.ofNat 94211330904401, Int.ofNat 83052268784519, Int.ofNat 32028036262532,
    Int.negSucc 9201945767453, Int.negSucc 25520456926943, Int.negSucc 23570134435727, Int.negSucc 15169583943795, Int.negSucc 7911577587107, Int.negSucc 3413458764544, Int.negSucc 1293426655109, Int.negSucc 420690156078
],
  [
    Int.ofNat 67206514350193050497065, Int.negSucc 123267664466721627671407, Int.ofNat 93266871886236380294981, Int.negSucc 53347303625615811297469, Int.ofNat 14482026461839115537134, Int.ofNat 14291713972686535093401, Int.negSucc 28640703172143657837037, Int.ofNat 29502402429840005897320,
    Int.negSucc 21565570799695425087624, Int.ofNat 10684947577951751289295, Int.negSucc 1523321877373208212339, Int.negSucc 3672173794588593099090, Int.ofNat 4977875050290166778256, Int.negSucc 3834022095063811859214, Int.ofNat 1913582610529464010572, Int.negSucc 361060286037894273323,
    Int.negSucc 417585269358761533127, Int.ofNat 553835511237190659879, Int.negSucc 377929667525843940495, Int.ofNat 162996795328573544237, Int.negSucc 31990310585358480332, Int.negSucc 11382722149167781236, Int.ofNat 10102129973331542535, Int.negSucc 763250608119026835,
    Int.negSucc 2657016463824840052, Int.ofNat 1311404315514927669, Int.ofNat 390552203885182744, Int.negSucc 660398722591790741, Int.ofNat 138684353876985920, Int.ofNat 205809514269073211, Int.negSucc 149790538324753625, Int.negSucc 21821059832664112,
    Int.ofNat 76126692651285203, Int.negSucc 24049861083054903, Int.negSucc 24688372522321261, Int.ofNat 22406353092428774, Int.ofNat 2003857770303574, Int.negSucc 11909100937042314, Int.ofNat 4156068920106393, Int.ofNat 4274849891369196,
    Int.negSucc 3958347766236387, Int.negSucc 642635158808118, Int.ofNat 2448794378789516, Int.negSucc 634057641796553, Int.negSucc 1172936411673112, Int.ofNat 908587857883736, Int.ofNat 338243272171516, Int.negSucc 760023308578512,
    Int.ofNat 131481324236420, Int.ofNat 438501968292846, Int.negSucc 334321298320794, Int.negSucc 133822512436795, Int.ofNat 341882190439601, Int.negSucc 59386531785804, Int.negSucc 237307503613457, Int.ofNat 153839456279653,
    Int.ofNat 115888690632582, Int.negSucc 193067796043740, Int.negSucc 45965991499355, Int.ofNat 194886649177093, Int.ofNat 36210310749864, Int.negSucc 169879792969493, Int.negSucc 71258910747653, Int.ofNat 114641455912707,
    Int.ofNat 117805809945153, Int.negSucc 27749437573795, Int.negSucc 135966373875957, Int.negSucc 90999894385045, Int.ofNat 35155439090127, Int.ofNat 97787066180745, Int.ofNat 77751621953427, Int.ofNat 29367514175774,
    Int.negSucc 12185287442441, Int.negSucc 26285903131182, Int.negSucc 22718038849464, Int.negSucc 14784905364559, Int.negSucc 7245739086270, Int.negSucc 3223407224368, Int.negSucc 1140769906395, Int.negSucc 386333464321
]
]

private def st_LHA_cc0_p1 : List (List Int) := [
  [
    Int.ofNat 8801454285574716050723, Int.negSucc 20860458271077102321479, Int.ofNat 29058117366019914614431, Int.negSucc 38229997710672100863209, Int.ofNat 43898363986494954844509, Int.negSucc 43105119938854256524847, Int.ofNat 35600721889909230852586, Int.negSucc 23697850799842768518612,
    Int.ofNat 11013122413816128034485, Int.negSucc 838468917080359403567, Int.negSucc 5050791118348464402708, Int.ofNat 6700219075157684473058, Int.negSucc 5458478080922696372066, Int.ofNat 3076673260310187515440, Int.negSucc 929632967140252925563, Int.negSucc 338366566441554122271,
    Int.ofNat 734895896851467958237, Int.negSucc 605246596348654483539, Int.ofNat 318534861130079411917, Int.negSucc 96057660704935728865, Int.negSucc 4987975479440941506, Int.ofNat 21619448983259917965, Int.negSucc 8546669979856585333, Int.negSucc 2026961222096873115,
    Int.ofNat 3449257810706943273, Int.negSucc 859385869980684632, Int.negSucc 838700815961786853, Int.ofNat 709424544989992225, Int.negSucc 225053355107886, Int.negSucc 288586153726343341, Int.ofNat 134425752997969080, Int.ofNat 62391898400420558,
    Int.negSucc 88514006858270179, Int.ofNat 12258320493095023, Int.ofNat 35745370063209947, Int.negSucc 22157273000923908, Int.negSucc 7450997886817535, Int.ofNat 14504094929176488, Int.negSucc 2834665199549843, Int.negSucc 6268474061955137,
    Int.ofNat 4391722990132638, Int.ofNat 1302627228616184, Int.negSucc 2946450731771264, Int.ofNat 671321775687723, Int.ofNat 1282631778904039, Int.negSucc 909243244027531, Int.negSucc 292939448391664, Int.ofNat 575014785148660,
    Int.negSucc 71579258221321, Int.negSucc 276372629990569, Int.ofNat 104715635449275, Int.ofNat 119600991388858, Int.negSucc 48950308289397, Int.negSucc 54731835539161, Int.ofNat 15131957167637, Int.ofNat 46975439868935,
    Int.negSucc 7500729147928, Int.negSucc 78172497721497, Int.negSucc 7990903560390, Int.ofNat 115744742556851, Int.ofNat 40522607620536, Int.negSucc 136812298846472, Int.negSucc 88079819657872, Int.ofNat 119409371218941,
    Int.ofNat 132327863387191, Int.negSucc 52776506729042, Int.negSucc 145914905222367, Int.negSucc 69947189139994, Int.ofNat 40731305700785, Int.ofNat 97610884307946, Int.ofNat 78124416842520, Int.ofNat 21754428178683,
    Int.negSucc 14125986415240, Int.negSucc 26365452507593, Int.negSucc 22790086118454, Int.negSucc 13464294872833, Int.negSucc 7004496389508, Int.negSucc 2786762247051, Int.negSucc 1070626319442, Int.negSucc 318879798692
],
  [
    Int.negSucc 48854160656771955590698, Int.ofNat 93518316943132973033871, Int.negSucc 81672765336402876896839, Int.ofNat 64201700144460548072816, Int.negSucc 44028097575151614569778, Int.ofNat 24349682953234555744339, Int.negSucc 7943057794580721558907, Int.negSucc 3427370656487701985762,
    Int.ofNat 9313786683859518874557, Int.negSucc 10502630633697977539178, Int.ofNat 8585918214782044809154, Int.negSucc 5360062437944672225329, Int.ofNat 2282692307852316723636, Int.negSucc 168670093326504369207, Int.negSucc 818402243571363227457, Int.ofNat 953849451065632539644,
    Int.negSucc 665323791637570082296, Int.ofNat 307497334469960640874, Int.negSucc 64056794888734606418, Int.negSucc 35459891153808686021, Int.ofNat 42357988186359902341, Int.negSucc 18461219128476158334, Int.negSucc 37520984953378141, Int.ofNat 5013886957033248813,
    Int.negSucc 2547166909928798733, Int.negSucc 341270878505102811, Int.ofNat 1056700345991200276, Int.negSucc 406039721207185096, Int.negSucc 202093785106494355, Int.ofNat 263144761360262966, Int.negSucc 47552230030645946, Int.negSucc 88409649507616623,
    Int.ofNat 64341842218341715, Int.ofNat 8129207057823371, Int.negSucc 33420584032260566, Int.ofNat 12290344831704404, Int.ofNat 10053986101553253, Int.negSucc 10702147896984580, Int.negSucc 34954212361081, Int.ofNat 5431930644486872,
    Int.negSucc 2443540575483804, Int.negSucc 1807231175158161, Int.ofNat 2186847000527672, Int.ofNat 31269736033536, Int.negSucc 1293793198946736, Int.ofNat 627226171210224, Int.ofNat 480186972015083, Int.negSucc 663183023795921,
    Int.ofNat 39699104906339, Int.ofNat 402786320710749, Int.negSucc 272201258347886, Int.negSucc 113605732831137, Int.ofNat 292172237318073, Int.negSucc 69363415695225, Int.negSucc 195369553881856, Int.ofNat 151887995579684,
    Int.ofNat 77918430047486, Int.negSucc 185263768278352, Int.negSucc 8684788231653, Int.ofNat 191767284039825, Int.negSucc 317241965821, Int.negSucc 179444909359366, Int.negSucc 39514673115701, Int.ofNat 139032087087812,
    Int.ofNat 98584211443213, Int.negSucc 61433125857452, Int.negSucc 139468203919841, Int.negSucc 67876263272989, Int.ofNat 55117211188681, Int.ofNat 101444070912614, Int.ofNat 69306675653983, Int.ofNat 19018511496637,
    Int.negSucc 17637958782355, Int.negSucc 27111587957867, Int.negSucc 21348981572434, Int.negSucc 13105921066715, Int.negSucc 6111080113960, Int.negSucc 2621140178363, Int.negSucc 883032127169, Int.negSucc 291124309286
],
  [
    Int.ofNat 27406176544449616023220, Int.negSucc 49520363633770226684272, Int.ofNat 35218767456443685630974, Int.negSucc 16041540951187610585771, Int.negSucc 2827164980354432552209, Int.ofNat 16935902912463305300558, Int.negSucc 23899181792234882071401, Int.ofNat 23813736522409604317974,
    Int.negSucc 18729347180227627850253, Int.ofNat 11541254914499653567894, Int.negSucc 4844201667145871687434, Int.ofNat 193424574259666775873, Int.ofNat 2051646002643372951441, Int.negSucc 2409113508075192006316, Int.ofNat 1753979025485960767618, Int.negSucc 866481624671440645030,
    Int.ofNat 201092795730660852845, Int.ofNat 119461077138712685019, Int.negSucc 178102968000303608272, Int.ofNat 117049039022459930103, Int.negSucc 43261430897433050002, Int.ofNat 1337532707889791701, Int.ofNat 9279748696805469860, Int.negSucc 5334128423898901047,
    Int.ofNat 206509539326218353, Int.ofNat 1506169489120245991, Int.negSucc 844640683361257932, Int.negSucc 78862553722135126, Int.ofNat 342205216389695826, Int.negSucc 145837299075878358, Int.negSucc 57243866107704607, Int.ofNat 86850547234633495,
    Int.negSucc 20406992267266196, Int.negSucc 26176540036892879, Int.ofNat 21869781272928952, Int.ofNat 599618111458140, Int.negSucc 10149282779338567, Int.ofNat 4797786029781263, Int.ofNat 2284149243310398, Int.negSucc 3382840184574565,
    Int.ofNat 612180083579791, Int.ofNat 1263654369546209, Int.negSucc 857733507908193, Int.negSucc 169193365699985, Int.ofNat 438963581820665, Int.negSucc 62437189710274, Int.negSucc 168807910649166, Int.ofNat 21238287350179,
    Int.ofNat 101591723560633, Int.negSucc 27604640017520, Int.negSucc 111615931402650, Int.ofNat 79463291908651, Int.ofNat 106461701753940, Int.negSucc 112717362300244, Int.negSucc 60317386190197, Int.ofNat 124550283200735,
    Int.ofNat 420871772079, Int.negSucc 139758078870033, Int.ofNat 29844027062267, Int.ofNat 156238906386736, Int.negSucc 19221347900734, Int.negSucc 164747467104452, Int.negSucc 28700119668185, Int.ofNat 145646085577524,
    Int.ofNat 92665709351881, Int.negSucc 82924807390752, Int.negSucc 141973067133941, Int.negSucc 48409341585941, Int.ofNat 64166302195066, Int.ofNat 100801155330443, Int.ofNat 65712120305835, Int.ofNat 11665525755399,
    Int.negSucc 19961107992607, Int.negSucc 27046103069186, Int.negSucc 20808819769088, Int.negSucc 11812469354854, Int.negSucc 5680167244250, Int.negSucc 2214083331418, Int.negSucc 791352046220, Int.negSucc 231131566425
],
  [
    Int.ofNat 10180501478148949774368, Int.negSucc 22472285078243379905038, Int.ofNat 27770020239189898068902, Int.negSucc 33631808204463098829242, Int.ofNat 37059913846459729059340, Int.negSucc 36013015227180394696271, Int.ofNat 30224992233780576322304, Int.negSucc 21175060354060343186315,
    Int.ofNat 11316240813724427609514, Int.negSucc 3008862057718873467119, Int.negSucc 2322529385354952129685, Int.ofNat 4485295595434124111061, Int.negSucc 4260989734554865161529, Int.ofNat 2840768747533980671182, Int.negSucc 1276784452427615087265, Int.ofNat 174279481903980130363,
    Int.ofNat 328344187959686259707, Int.negSucc 389462989953001980388, Int.ofNat 252214041157187620331, Int.negSucc 99735592964852361918, Int.ofNat 10234937008676147183, Int.ofNat 16757327691356660682, Int.negSucc 12096828460132127050, Int.ofNat 2190882436845529166,
    Int.ofNat 2271486114355327735, Int.negSucc 1856355003286574982, Int.ofNat 238959718153244905, Int.ofNat 495252954417708857, Int.negSucc 333486997778091582, Int.negSucc 9495630634475222, Int.ofNat 126970206678507633, Int.negSucc 58563532271680400,
    Int.negSucc 20350513698596067, Int.ofNat 32470728125831228, Int.negSucc 7068873055340755, Int.negSucc 9824344487011184, Int.ofNat 7260847387734437, Int.ofNat 900590821561017, Int.negSucc 3485093472428533, Int.ofNat 1103175472741474,
    Int.ofNat 1056407362791796, Int.negSucc 963657063175541, Int.negSucc 2836705629956, Int.ofNat 432293225931859, Int.negSucc 218029317466567, Int.negSucc 27910025908944, Int.ofNat 86156518325374, Int.negSucc 105829275789160,
    Int.ofNat 63489699954368, Int.ofNat 32265145819083, Int.negSucc 122174970949717, Int.ofNat 79458915419614, Int.ofNat 99348048854247, Int.negSucc 128864468445144, Int.negSucc 32516219887195, Int.ofNat 129312196619218,
    Int.negSucc 35236594429712, Int.negSucc 129862962519879, Int.ofNat 64539799803317, Int.ofNat 141792529224933, Int.negSucc 49903240683430, Int.negSucc 157024060960370, Int.negSucc 2897959953901, Int.ofNat 150857456904521,
    Int.ofNat 74443190295665, Int.negSucc 100297427384888, Int.negSucc 138768921369962, Int.negSucc 32033754055328, Int.ofNat 75657755771069, Int.ofNat 100046699017849, Int.ofNat 58439405183254, Int.ofNat 5932691223510,
    Int.negSucc 22805949191683, Int.negSucc 26955012077283, Int.negSucc 19578219481660, Int.negSucc 10889109414698, Int.negSucc 4958420768830, Int.negSucc 1943872922840, Int.negSucc 647456373958, Int.negSucc 194410003858
],
  [
    Int.negSucc 23444822609862399975383, Int.ofNat 46099884404909030614423, Int.negSucc 43544060481094486847539, Int.ofNat 38841371495660530567844, Int.negSucc 31835420702871811810584, Int.ofNat 22974873741689696716865, Int.negSucc 13395064957205896475476, Int.ofNat 4619223404067170414935,
    Int.ofNat 1976021375122726428940, Int.negSucc 5653713702405200444947, Int.ofNat 6525107073708008162351, Int.negSucc 5397064893320447798908, Int.ofNat 3371420053689240187613, Int.negSucc 1413131262485383524651, Int.ofNat 78557084078122366805, Int.ofNat 521961486392466702947,
    Int.negSucc 580031308902674973464, Int.ofNat 384130720166662689963, Int.negSucc 162749852239283325819, Int.ofNat 23777780627336144025, Int.ofNat 25176047745686353808, Int.negSucc 22558395730364154874, Int.ofNat 6983689207345967968, Int.ofNat 2349350149274897153,
    Int.negSucc 3444542784925376957, Int.ofNat 1181335785453902532, Int.ofNat 481760782247636085, Int.negSucc 656546311469073333, Int.ofNat 175471994369240922, Int.ofNat 145205366046095752, Int.negSucc 137489927656655652, Int.ofNat 13476003183978728,
    Int.ofNat 45964349974803872, Int.negSucc 26995562205880616, Int.negSucc 5524597239475146, Int.ofNat 13119420051891708, Int.negSucc 3505432010690218, Int.negSucc 3747603958912316, Int.ofNat 2787970362210945, Int.ofNat 536251847292958,
    Int.negSucc 1278315558359957, Int.ofNat 68641772431009, Int.ofNat 637063304515257, Int.negSucc 178821017926488, Int.negSucc 360828225647026, Int.ofNat 279792081122959, Int.ofNat 112790013303585, Int.negSucc 278217582987480,
    Int.ofNat 76475516159712, Int.ofNat 139966304875444, Int.negSucc 160948667389590, Int.ofNat 19658058411580, Int.ofNat 152549550532232, Int.negSucc 109399862635660, Int.negSucc 83182867544578, Int.ofNat 136252460646762,
    Int.negSucc 4734661309423, Int.negSucc 147729342609511, Int.ofNat 62996394570406, Int.ofNat 159852126131988, Int.negSucc 73600800478841, Int.negSucc 171532270175422, Int.ofNat 33367896127383, Int.ofNat 164248866831058,
    Int.ofNat 41898018550914, Int.negSucc 117472010927444, Int.negSucc 127002410394151, Int.negSucc 16302457340198, Int.ofNat 86073845368287, Int.ofNat 98952755222539, Int.ofNat 49655081707844, Int.negSucc 227159138025,
    Int.negSucc 25041935746053, Int.negSucc 26693798120891, Int.negSucc 18223586080021, Int.negSucc 9805191942926, Int.negSucc 4319158415814, Int.negSucc 1633480492392, Int.negSucc 534080994457, Int.negSucc 152759383829
],
  [
    Int.ofNat 12890002020968783323583, Int.negSucc 24279927823348957676248, Int.ofNat 20039179713300907134582, Int.negSucc 13799534003038371737270, Int.ofNat 6666332583871139227008, Int.ofNat 102292376035690048262, Int.negSucc 5376114337680848028723, Int.ofNat 8431405379891673064017,
    Int.negSucc 9126278873799764880493, Int.ofNat 7894582259027017303540, Int.negSucc 5552720454548470292671, Int.ofNat 2997995393767079222963, Int.negSucc 924008624834635222863, Int.negSucc 338453031649706420011, Int.ofNat 815519784296681323557, Int.negSucc 758810485383204703729,
    Int.ofNat 474268094520076329127, Int.negSucc 192482713775673010202, Int.ofNat 19518801250148521899, Int.ofNat 41577506889506096847, Int.negSucc 36953060604273818198, Int.ofNat 13996138844382352379, Int.ofNat 1563152725248760169, Int.negSucc 5242623450526475281,
    Int.ofNat 2727485121531205868, Int.ofNat 78489691184765091, Int.negSucc 959472996749699319, Int.ofNat 515828128440279815, Int.ofNat 53874970069494475, Int.negSucc 215152285146601216, Int.ofNat 93356432446500916, Int.ofNat 32654700901053650,
    Int.negSucc 51768137033075485, Int.ofNat 12507048334696980, Int.ofNat 14331948941842740, Int.negSucc 11487665811977693, Int.negSucc 665810633308401, Int.ofNat 4905466634510810, Int.negSucc 1756736150544229, Int.negSucc 1272374221450299,
    Int.ofNat 1138228167662944, Int.ofNat 121954497030499, Int.negSucc 401714684767133, Int.negSucc 19833090817850, Int.ofNat 174147831899285, Int.ofNat 93849716948568, Int.negSucc 223440900549462, Int.negSucc 42305299895484,
    Int.ofNat 239710399796218, Int.negSucc 104828613946837, Int.negSucc 160369585529433, Int.ofNat 210135750464373, Int.ofNat 48074640471396, Int.negSucc 211510878653576, Int.ofNat 50823400637048, Int.ofNat 153926263944943,
    Int.negSucc 119094626333087, Int.negSucc 110688519148328, Int.ofNat 141192077902935, Int.ofNat 104981387336967, Int.negSucc 120395320388469, Int.negSucc 128227085911294, Int.ofNat 61046824845444, Int.ofNat 148330848443661,
    Int.ofNat 24179979873283, Int.negSucc 130841100442303, Int.negSucc 121844088899805, Int.ofNat 7254727970367, Int.ofNat 95820016189687, Int.ofNat 93037331297734, Int.ofNat 41908726581101, Int.negSucc 6877184921428,
    Int.negSucc 27151046154367, Int.negSucc 25737756723948, Int.negSucc 16914330942725, Int.negSucc 8614280214504, Int.negSucc 3704127300921, Int.negSucc 1343024338476, Int.negSucc 427282611275, Int.negSucc 117620546525
],
  [
    Int.ofNat 1340848722971919500390, Int.negSucc 3510930552003934466466, Int.ofNat 5718210128942995609460, Int.negSucc 8560074621816557205720, Int.ofNat 11087299619296378473265, Int.negSucc 12466751654726266742491, Int.ofNat 12249936028347609424857, Int.negSucc 10492911968709093481430,
    Int.ofNat 7692309403881058643898, Int.negSucc 4575324544961497183426, Int.ofNat 1836353298639021940833, Int.ofNat 74495907192049790668, Int.negSucc 1039209088713440033109, Int.ofNat 1225035450459312569359, Int.negSucc 949288596413046805327, Int.ofNat 529245551770278435660,
    Int.negSucc 179662585830166965332, Int.negSucc 16228908144165919741, Int.ofNat 75460433441839725596, Int.negSucc 58898120359527062515, Int.ofNat 23405277526759391744, Int.ofNat 518743829260011679, Int.negSucc 7517743740032323440, Int.ofNat 4861685718524804264,
    Int.negSucc 708006593646911207, Int.negSucc 1175048689885392883, Int.ofNat 960748095178000690, Int.negSucc 162551865893959066, Int.negSucc 247356688155420644, Int.ofNat 198703503156188358, Int.negSucc 18561242694352015, Int.negSucc 63933941447164470,
    Int.ofNat 40216315280010568, Int.ofNat 3918298977025118, Int.negSucc 17111739260639700, Int.ofNat 6362335189291641, Int.ofNat 3715023888375062, Int.negSucc 3893751895072941, Int.negSucc 59156728369836, Int.ofNat 1580010241719400,
    Int.negSucc 409705893484745, Int.negSucc 625694272308280, Int.ofNat 415066706294295, Int.ofNat 207132070298912, Int.negSucc 310434153072202, Int.ofNat 17569228569484, Int.ofNat 134397950940113, Int.negSucc 82433865158737,
    Int.negSucc 12325864605486, Int.ofNat 25944191458440, Int.negSucc 28467340411576, Int.ofNat 51044787449851, Int.ofNat 24391218761403, Int.negSucc 81304259005693, Int.ofNat 6901564919947, Int.ofNat 75590710185765,
    Int.negSucc 58176812688100, Int.negSucc 77864639736864, Int.ofNat 101596354649321, Int.ofNat 99478747990083, Int.negSucc 117126359434705, Int.negSucc 134060163484272, Int.ofNat 88239981794751, Int.ofNat 158561088002676,
    Int.negSucc 14657553957085, Int.negSucc 147684375116341, Int.negSucc 98806068961993, Int.ofNat 26002829104461, Int.ofNat 101907707036754, Int.ofNat 88897303654619, Int.ofNat 31037841520310, Int.negSucc 12841791050840,
    Int.negSucc 28367026873562, Int.negSucc 24867562108253, Int.negSucc 15201705822735, Int.negSucc 7530284882438, Int.negSucc 3074702557364, Int.negSucc 1087666808483, Int.negSucc 329297759074, Int.negSucc 88737903113
],
  [
    Int.negSucc 7034223464558845409579, Int.ofNat 14140370982240478351402, Int.negSucc 14216770231809969090905, Int.ofNat 13952457825560795065050, Int.negSucc 12978748153416358182274, Int.ofNat 11104570575168286390324, Int.negSucc 8438113194694182626534, Int.ofNat 5372233524942885316929,
    Int.negSucc 2444617977465906742646, Int.ofNat 142096146650115506222, Int.ofNat 1261056497380945511808, Int.negSucc 1765537165207063512214, Int.ofNat 1597591716977362323967, Int.negSucc 1086632846088576024133, Int.ofNat 533850688028745466898, Int.negSucc 126498545728774237186,
    Int.negSucc 80121762683496442913, Int.ofNat 126118484450358275531, Int.negSucc 88928261241904593325, Int.ofNat 35467453170929302331, Int.negSucc 515711219136622845, Int.negSucc 10654635756660249809, Int.ofNat 7791140033528352702, Int.negSucc 1913085171147181775,
    Int.negSucc 1322031453593004824, Int.ofNat 1520922763341617414, Int.negSucc 510757321493094179, Int.negSucc 219607791006541343, Int.ofNat 314978493980634595, Int.negSucc 105088732268036019, Int.negSucc 55283533513900778, Int.ofNat 69194004134436137,
    Int.negSucc 16461473558040643, Int.negSucc 17218528709816454, Int.ofNat 14605159175937995, Int.negSucc 578319388713677, Int.negSucc 5004883522978388, Int.ofNat 2198087318500220, Int.ofNat 908934020097462, Int.negSucc 884660469376206,
    Int.negSucc 247509536470332, Int.ofNat 358978195227726, Int.ofNat 277898798553793, Int.negSucc 421104432838798, Int.negSucc 58196688500211, Int.ofNat 422620653257999, Int.negSucc 238278776930384, Int.negSucc 215047373723828,
    Int.ofNat 324575153416777, Int.negSucc 54534246564476, Int.negSucc 214718218528087, Int.ofNat 221407038893735, Int.ofNat 54485862631102, Int.negSucc 236195886754543, Int.ofNat 72882065429882, Int.ofNat 160312685791939,
    Int.negSucc 155396892353410, Int.negSucc 87475748448482, Int.ofNat 189549506005892, Int.ofNat 60372668971410, Int.negSucc 181422992033846, Int.negSucc 81998116937605, Int.ofNat 131422053013627, Int.ofNat 123456771610939,
    Int.negSucc 44443995639900, Int.negSucc 146911569908552, Int.negSucc 84940368588746, Int.ofNat 48458871895183, Int.ofNat 109052046759288, Int.ofNat 78464532097559, Int.ofNat 21436094449581, Int.negSucc 18409219267417,
    Int.negSucc 29479912414106, Int.negSucc 23198672373138, Int.negSucc 13621192295384, Int.negSucc 6365796596701, Int.negSucc 2520898018562, Int.negSucc 846880510226, Int.negSucc 250111560161, Int.negSucc 62942954311
]
]

private def st_LHA_cc0_p2 : List (List Int) := [
  [
    Int.ofNat 5070747786686367675665, Int.negSucc 9906377907536682814329, Int.ofNat 9176921512020509738528, Int.negSucc 7913418770370018405764, Int.ofNat 6136354162136046992619, Int.negSucc 3993169426782841668675, Int.ofNat 1766264215448114101792, Int.ofNat 193919333046780179499,
    Int.negSucc 1582947896070214984203, Int.ofNat 2248000729687966726660, Int.negSucc 2233547997319208658963, Int.ofNat 1747740801106687868046, Int.negSucc 1070394307162314788204, Int.ofNat 449057664901876170416, Int.negSucc 28613972197473565058, Int.negSucc 163523563268902895542,
    Int.ofNat 184325344606697564251, Int.negSucc 121456302803603262442, Int.ofNat 47880055102359952194, Int.negSucc 915672324276664863, Int.negSucc 14759861108191334878, Int.ofNat 11549339743625323800, Int.negSucc 3557616026689332555, Int.negSucc 1409229049333512728,
    Int.ofNat 2225210806584379877, Int.negSucc 1017231802911571324, Int.negSucc 118647805366543970, Int.ofNat 440292596366978779, Int.negSucc 230943492671325283, Int.negSucc 20386750369822298, Int.ofNat 95693984006122538, Int.negSucc 46197615179256945,
    Int.negSucc 9851266531504495, Int.ofNat 21645388396434014, Int.negSucc 6862479316919999, Int.negSucc 4614071326519472, Int.ofNat 4236480127790273, Int.ofNat 130425047192936, Int.negSucc 1544195711048855, Int.ofNat 279459330368045,
    Int.ofNat 600910819027336, Int.negSucc 160749824459018, Int.negSucc 330617455304217, Int.ofNat 151208544604529, Int.ofNat 238962438755784, Int.negSucc 214645269238625, Int.negSucc 152652400879377, Int.ofNat 246544234355792,
    Int.ofNat 13012932608984, Int.negSucc 220302359653690, Int.ofNat 111914598260238, Int.ofNat 151304261945713, Int.negSucc 157018552046635, Int.negSucc 63495835025347, Int.ofNat 144598173031589, Int.negSucc 9299143559030,
    Int.negSucc 132608144989759, Int.ofNat 31903877266971, Int.ofNat 136567071529891, Int.negSucc 5693981598715, Int.negSucc 145896720901441, Int.negSucc 53354531180794, Int.ofNat 132423410263182, Int.ofNat 116844147050430,
    Int.negSucc 75568604976037, Int.negSucc 158211666495583, Int.negSucc 54386438685962, Int.ofNat 70148633139827, Int.ofNat 107817321249220, Int.ofNat 69722156641393, Int.ofNat 10510358558959, Int.negSucc 23663737294526,
    Int.negSucc 29282661917907, Int.negSucc 21577100473606, Int.negSucc 11814719617488, Int.negSucc 5306217593949, Int.negSucc 1995181964776, Int.negSucc 647977167284, Int.negSucc 179405435142, Int.negSucc 44778534692
],
  [
    Int.negSucc 1133719563686930882705, Int.ofNat 2072823417359085697622, Int.negSucc 1509327198750632936302, Int.ofNat 644908617611717590303, Int.ofNat 393289317017599040400, Int.negSucc 1422750538862994658198, Int.ofNat 2239132227373645741491, Int.negSucc 2674583891163733996035,
    Int.ofNat 2656286948635080715618, Int.negSucc 2234909183076267787888, Int.ofNat 1565710729604086256763, Int.negSucc 849283368250319215781, Int.ofNat 259513501793515185537, Int.ofNat 108770706983191657504, Int.negSucc 252681307907821658315, Int.ofNat 236323890585589486209,
    Int.negSucc 146981944750980338859, Int.ofNat 55937807583382656645, Int.ofNat 733869485295004673, Int.negSucc 19781124226469721986, Int.ofNat 15799789876376568588, Int.negSucc 5450210113473985241, Int.negSucc 1484609134803960732, Int.ofNat 3078830149236324817,
    Int.negSucc 1693487479534442787, Int.ofNat 69628108646963317, Int.ofNat 570756643210333299, Int.negSucc 401914973203067659, Int.ofNat 47560354441177133, Int.ofNat 117535357372937351, Int.negSucc 86810914422402425, Int.ofNat 6668252930406861,
    Int.ofNat 27421147648207826, Int.negSucc 16145992296334132, Int.negSucc 1988312344283457, Int.ofNat 6155269360423979, Int.negSucc 1320825812493312, Int.negSucc 1826954880481572, Int.ofNat 705552487817327, Int.ofNat 1020421349510021,
    Int.negSucc 740169213209452, Int.negSucc 479974056844475, Int.ofNat 826861344902257, Int.negSucc 132157986416092, Int.negSucc 500450996641258, Int.ofNat 395472837091243, Int.ofNat 61513119287580, Int.negSucc 301544173680368,
    Int.ofNat 153247209239280, Int.ofNat 75916352201843, Int.negSucc 137303179232673, Int.ofNat 96253479932690, Int.ofNat 38139204868780, Int.negSucc 144524330228857, Int.ofNat 54185612098986, Int.ofNat 96681883536670,
    Int.negSucc 127833183384480, Int.negSucc 30301285385029, Int.ofNat 176874872743904, Int.negSucc 4083982195827, Int.negSucc 197906911408901, Int.negSucc 13835813740615, Int.ofNat 179719096494204, Int.ofNat 70504466880833,
    Int.negSucc 115717417194118, Int.negSucc 139849145605671, Int.negSucc 28938915852362, Int.ofNat 86043116210482, Int.ofNat 109120669189123, Int.ofNat 55932629007338, Int.negSucc 89242717812, Int.negSucc 27172048103063,
    Int.negSucc 28990196191496, Int.negSucc 19383433806839, Int.negSucc 10086036510954, Int.negSucc 4290902604952, Int.negSucc 1542588314653, Int.negSucc 472549635238, Int.negSucc 127907486857, Int.negSucc 28502080292
],
  [
    Int.negSucc 1140297571206146013950, Int.ofNat 2341347948039207612870, Int.negSucc 2503592119929141740588, Int.ofNat 2709772983986010908944, Int.negSucc 2874387240730132301731, Int.ofNat 2904151528401317812626, Int.negSucc 2727510769023476638484, Int.ofNat 2324120870543402441338,
    Int.negSucc 1740036474334291893328, Int.ofNat 1077982613248863177551, Int.negSucc 463696658394739813019, Int.ofNat 2211349021894571354, Int.ofNat 256128960447114900072, Int.negSucc 325159595857775404173, Int.ofNat 266071475597805312223, Int.negSucc 155406270371259314420,
    Int.ofNat 54627303399330635517, Int.ofNat 5893628794234576910, Int.negSucc 25395771972361154017, Int.ofNat 19806894209189560915, Int.negSucc 7105010161294946128, Int.negSucc 1701495759713829404, Int.ofNat 4067240092434629049, Int.negSucc 2505147131163533453,
    Int.ofNat 337848789639480793, Int.ofNat 702014824739166691, Int.negSucc 620208428122823726, Int.ofNat 156801688694784102, Int.ofNat 129155054303231138, Int.negSucc 138836360970386356, Int.ofNat 35356134177321673, Int.ofNat 30526312768436190,
    Int.negSucc 28921934222813592, Int.ofNat 3315569092318736, Int.ofNat 8675760597501074, Int.negSucc 4437149858570655, Int.negSucc 1771529551839711, Int.ofNat 2093917314033202, Int.ofNat 559320899310672, Int.negSucc 1358465154905814,
    Int.negSucc 46677612416038, Int.ofNat 1111830051544558, Int.negSucc 503671129681110, Int.negSucc 595163083071047, Int.ofNat 757270888942798, Int.negSucc 30615063542118, Int.negSucc 595545484950600, Int.ofNat 395083785833950,
    Int.ofNat 203817006852443, Int.negSucc 423336345254524, Int.ofNat 137544238985100, Int.ofNat 264610922321495, Int.negSucc 278878971469041, Int.negSucc 71196166548680, Int.ofNat 257393850729808, Int.negSucc 75777330018274,
    Int.negSucc 191267629196791, Int.ofNat 139136010652428, Int.ofNat 149554185774908, Int.negSucc 126579271559987, Int.negSucc 145702352021914, Int.ofNat 58523304325718, Int.ofNat 150517006687849, Int.ofNat 35422674991428,
    Int.negSucc 128086183763494, Int.negSucc 136048396326283, Int.ofNat 3028174221922, Int.ofNat 105890304998102, Int.ofNat 99774216317901, Int.ofNat 42578919704242, Int.negSucc 9360148988458, Int.negSucc 30613044315484,
    Int.negSucc 27400896585813, Int.negSucc 17139862925392, Int.negSucc 8378741667579, Int.negSucc 3368644459774, Int.negSucc 1148827411810, Int.negSucc 338260174864, Int.negSucc 83055044698, Int.negSucc 19152832310
],
  [
    Int.ofNat 1365291582738836701822, Int.negSucc 2708053223786310419362, Int.ofNat 2632929910180755600520, Int.negSucc 2485704572274309714931, Int.ofNat 2243834687039123196659, Int.negSucc 1894816720083910514407, Int.ofNat 1449152192455762062662, Int.negSucc 946936611475314718049,
    Int.ofNat 452733180694062400897, Int.negSucc 38231898821347478905, Int.negSucc 241160724501252906073, Int.ofNat 365329287497347903408, Int.negSucc 354841660501971551495, Int.ofNat 260154408686454623203, Int.negSucc 140283454554610004474, Int.ofNat 41477013982064154318,
    Int.ofNat 14725700296475932476, Int.negSucc 30674255116884437224, Int.ofNat 22491262308615783322, Int.negSucc 7821930605020585125, Int.negSucc 2296725824495571731, Int.ofNat 5149881820499222122, Int.negSucc 3350578751358887757, Int.ofNat 631199253389636081,
    Int.ofNat 840721077099940638, Int.negSucc 879976189065873489, Int.ofNat 308406993977669541, Int.ofNat 125984344423376168, Int.negSucc 202183008285458691, Int.ofNat 80837411968085031, Int.ofNat 27056020202968118, Int.negSucc 45192238783225973,
    Int.ofNat 13624820603813846, Int.ofNat 10118185195336670, Int.negSucc 9257220092248673, Int.negSucc 754143337777290, Int.ofNat 4307411289841851, Int.negSucc 918613599375693, Int.negSucc 2194885180370624, Int.ofNat 1507357576339774,
    Int.ofNat 748263663947295, Int.negSucc 1349089083704254, Int.ofNat 217820515083585, Int.ofNat 745192623807349, Int.negSucc 538538973116654, Int.negSucc 219255266839080, Int.ofNat 441170584426610, Int.negSucc 63471367577787,
    Int.negSucc 252913243209654, Int.ofNat 147974654565443, Int.ofNat 120160350514602, Int.negSucc 118463323544147, Int.negSucc 45515222897649, Int.ofNat 65470550239096, Int.ofNat 14404494557655, Int.negSucc 49645507966608,
    Int.negSucc 32432879119311, Int.ofNat 64654450994988, Int.ofNat 82740022130027, Int.negSucc 81204597835647, Int.negSucc 140765124077828, Int.ofNat 65765365194674, Int.ofNat 175517985432565, Int.negSucc 6843456158775,
    Int.negSucc 166441671486513, Int.negSucc 102602753128847, Int.ofNat 38106311857156, Int.ofNat 110806531472788, Int.ofNat 92301493384614, Int.ofNat 27715021986603, Int.negSucc 19059839001073, Int.negSucc 31583466551193,
    Int.negSucc 25576662284634, Int.negSucc 14726364811409, Int.negSucc 6725154487195, Int.negSucc 2572590912290, Int.negSucc 828366516761, Int.negSucc 225059009278, Int.negSucc 55509902520, Int.negSucc 10259130742
],
  [
    Int.negSucc 672908005274719520732, Int.ofNat 1308002514628411957811, Int.negSucc 1195376715840644033258, Int.ofNat 1011705495694481800967, Int.negSucc 767070141947253407871, Int.ofNat 481480405249814839837, Int.negSucc 186128861499295581636, Int.negSucc 80065030460365418103,
    Int.ofNat 279103469420750778753, Int.negSucc 385267760765304966780, Int.ofNat 394302838767718458274, Int.negSucc 325556229831700610978, Int.ofNat 215173191119746188710, Int.negSucc 102950422505626255234, Int.ofNat 18800034869299006708, Int.ofNat 25140841350936463122,
    Int.negSucc 33958017144769759632, Int.ofNat 22669706076917906456, Int.negSucc 6939349576302554014, Int.negSucc 3461637660666648993, Int.ofNat 6229670909258775153, Int.negSucc 4060635880333884247, Int.ofNat 843635540689541462, Int.ofNat 1009410751714947950,
    Int.negSucc 1164197965577688289, Int.ofNat 487767916275941365, Int.ofNat 109469604111708835, Int.negSucc 274184374215657467, Int.ofNat 143894192981583251, Int.ofNat 14138297696805030, Int.negSucc 64524771555133561, Int.ofNat 31450664712969733,
    Int.ofNat 8200781616420684, Int.negSucc 16104724495375980, Int.ofNat 3428420071924103, Int.ofNat 5762846918322554, Int.negSucc 3668617025329421, Int.negSucc 1954262688321436, Int.ofNat 3195860981114712, Int.negSucc 250996817981005,
    Int.negSucc 2096341245192524, Int.ofNat 1444313816777684, Int.ofNat 553544787972652, Int.negSucc 1350107620362490, Int.ofNat 509530801654992, Int.ofNat 555028935481562, Int.negSucc 736015940170083, Int.ofNat 117154421350197,
    Int.ofNat 416463197002020, Int.negSucc 350642316480061, Int.negSucc 5166871872229, Int.ofNat 272652685228081, Int.negSucc 224955444120819, Int.negSucc 89471396545011, Int.ofNat 248459565150457, Int.negSucc 81067974912287,
    Int.negSucc 179435475216583, Int.ofNat 183139796394865, Int.ofNat 116095603309454, Int.negSucc 208691969778554, Int.negSucc 102432779416419, Int.ofNat 164734792103404, Int.ofNat 125725538888966, Int.negSucc 71117646996717,
    Int.negSucc 153152789615580, Int.negSucc 75811983394211, Int.ofNat 62980385986720, Int.ofNat 121736075111924, Int.ofNat 76395026499502, Int.ofNat 11625292518737, Int.negSucc 25131136565671, Int.negSucc 32337566265692,
    Int.negSucc 22956310367827, Int.negSucc 12203180811549, Int.negSucc 5288844454366, Int.negSucc 1877320600195, Int.negSucc 566798846815, Int.negSucc 149922855936, Int.negSucc 30797277145, Int.negSucc 6697314317
],
  [
    Int.ofNat 54853081437131575357, Int.negSucc 88678619346917652390, Int.ofNat 28443324996428380770, Int.ofNat 62411457310015007465, Int.negSucc 169707653923785202652, Int.ofNat 274750822900895496868, Int.negSucc 357063491660957831713, Int.ofNat 398891900667788327024,
    Int.negSucc 390467538063677169396, Int.ofNat 333947042996451710358, Int.negSucc 243808903949940643476, Int.ofNat 142708057642332042025, Int.negSucc 53973579067951947378, Int.negSucc 6154702320157360828, Int.ofNat 33083008549340980788, Int.negSucc 33315546187457792358,
    Int.ofNat 19540424004873417528, Int.negSucc 4211541009783821278, Int.negSucc 5143866738259794181, Int.ofNat 7105671940372050573, Int.negSucc 4419683751154989650, Int.ofNat 840679315183473651, Int.ofNat 1241444736761119728, Int.negSucc 1447557652310943197,
    Int.ofNat 664202908929728120, Int.ofNat 90528174013088748, Int.negSucc 351341964727644475, Int.ofNat 220584733734541680, Int.negSucc 9366660622234131, Int.negSucc 84111405392316918, Int.ofNat 56453241837584659, Int.ofNat 1280279722344921,
    Int.negSucc 24044783734593515, Int.ofNat 11528069327249551, Int.ofNat 5431922852891193, Int.negSucc 8024232453760687, Int.ofNat 675664167037822, Int.ofNat 4289068702926429, Int.negSucc 2502553955047497, Int.negSucc 1440037808006888,
    Int.ofNat 2466848735398111, Int.negSucc 407696420320068, Int.negSucc 1452400669259099, Int.ofNat 1140464260476301, Int.ofNat 297900114832356, Int.negSucc 1020613453858614, Int.ofNat 413928748771769, Int.ofNat 493331825745446,
    Int.negSucc 589201241884625, Int.ofNat 13445637788689, Int.ofNat 437058298985888, Int.negSucc 268876487549746, Int.negSucc 190705845098547, Int.ofNat 292003478731069, Int.negSucc 6232373287024, Int.negSucc 225958045863193,
    Int.ofNat 89289066311326, Int.ofNat 168749232125104, Int.negSucc 70773649719314, Int.negSucc 146847813615647, Int.negSucc 8555235997695, Int.ofNat 132135160191589, Int.ofNat 98637974280357, Int.negSucc 90999114479741,
    Int.negSucc 169479732469191, Int.negSucc 36549141456545, Int.ofNat 99158925108792, Int.ofNat 113840723153249, Int.ofNat 59623764738873, Int.negSucc 1291486221419, Int.negSucc 31699050402868, Int.negSucc 30882922319769,
    Int.negSucc 19930543696071, Int.negSucc 9930351697671, Int.negSucc 3930838551778, Int.negSucc 1325241941350, Int.negSucc 377632972399, Int.negSucc 86429404431, Int.negSucc 19656282188, Int.negSucc 2577478630
],
  [
    Int.ofNat 174626178745355963292, Int.negSucc 353051885389736976156, Int.ofNat 362678041022353444726, Int.negSucc 373138134260610673585, Int.ofNat 377228455033558563033, Int.negSucc 367262393131386388885, Int.ofNat 337365715509506522439, Int.negSucc 285824676229610551514,
    Int.ofNat 216614286749989886810, Int.negSucc 139192352833947637830, Int.ofNat 66154676276114597229, Int.negSucc 9318877790158127618, Int.negSucc 24248952862183965198, Int.ofNat 34465710589412925349, Int.negSucc 27626770629341616215, Int.ofNat 13273139533748602736,
    Int.negSucc 128766971919656421, Int.negSucc 6905363422360841174, Int.ofNat 7457467554254788812, Int.negSucc 4214739871572910444, Int.ofNat 512918381082224622, Int.ofNat 1553436630027212359, Int.negSucc 1691028240234109133, Int.ofNat 791483633493892345,
    Int.ofNat 92548791845747594, Int.negSucc 433678400567724230, Int.ofNat 303438603362735294, Int.negSucc 40377901595076707, Int.negSucc 102213996421805825, Int.ofNat 87317348074638237, Int.negSucc 12389867531937106, Int.negSucc 30440552488240235,
    Int.ofNat 22776204437625656, Int.ofNat 1969480555258091, Int.negSucc 12375515252745564, Int.ofNat 5341873908741236, Int.ofNat 4261958275829379, Int.negSucc 5597495579664921, Int.ofNat 646777347544436, Int.ofNat 3181493733533180,
    Int.negSucc 2381997557699312, Int.negSucc 543953626680842, Int.ofNat 1832491134551272, Int.negSucc 808931653194213, Int.negSucc 652099241370927, Int.ofNat 889183974455827, Int.negSucc 127812732529938, Int.negSucc 464177026655844,
    Int.ofNat 336424535497977, Int.ofNat 99194548083155, Int.negSucc 212322360983273, Int.ofNat 61006203175751, Int.ofNat 32147633588316, Int.negSucc 67385890243493, Int.ofNat 55243972712812, Int.negSucc 13045042967095,
    Int.negSucc 53286777817855, Int.ofNat 113513243088438, Int.ofNat 20567032605072, Int.negSucc 188447834951760, Int.negSucc 14308586889888, Int.ofNat 207206943257582, Int.ofNat 51680093505909, Int.negSucc 164516189940009,
    Int.negSucc 133154192329845, Int.ofNat 12363229981273, Int.ofNat 109025901362686, Int.ofNat 109407188974924, Int.ofNat 41089691222393, Int.negSucc 16422846662960, Int.negSucc 33750158682055, Int.negSucc 28796342681851,
    Int.negSucc 16887949871944, Int.negSucc 7581526354526, Int.negSucc 2871516237208, Int.negSucc 887287936987, Int.negSucc 226745828054, Int.negSucc 54098695913, Int.negSucc 8113311856, Int.negSucc 1839933919
],
  [
    Int.negSucc 144284155797201568534, Int.ofNat 285252828640771524294, Int.negSucc 274870250638433837267, Int.ofNat 256340169030439346902, Int.negSucc 228575378551720677399, Int.ofNat 191373613912268296421, Int.negSucc 146282395675959214962, Int.ofNat 97053935571952609404,
    Int.negSucc 49329342123319054434, Int.ofNat 9416763312666177592, Int.ofNat 17557491535103840830, Int.negSucc 29429179491506453874, Int.ofNat 27861273119957379334, Int.negSucc 17757547270873552074, Int.ofNat 5369766803393407515, Int.ofNat 4058488468751925844,
    Int.negSucc 7999556640656920772, Int.ofNat 6944723704252901929, Int.negSucc 3332087978950718465, Int.negSucc 149380929525487966, Int.ofNat 1906482074878770307, Int.negSucc 1835367164789700095, Int.ofNat 816707396980254353, Int.ofNat 142414387015827344,
    Int.negSucc 520890484618159606, Int.ofNat 379458216475685194, Int.negSucc 68896554873416473, Int.negSucc 120716917864423559, Int.ofNat 121848629490019134, Int.negSucc 31755789350359287, Int.negSucc 34369562492950849, Int.ofNat 36736948664585250,
    Int.negSucc 5915223571497240, Int.negSucc 14892169578464875, Int.ofNat 11639031086207613, Int.ofNat 1710432577689174, Int.negSucc 7899116322398910, Int.ofNat 3708626534108915, Int.ofNat 2758405155889798, Int.negSucc 4220291621602254,
    Int.ofNat 970270914943298, Int.ofNat 2182370217603731, Int.negSucc 2139017004736046, Int.ofNat 1683666394533, Int.ofNat 1411289294946401, Int.negSucc 1013755675705558, Int.negSucc 251462513876945, Int.ofNat 883297431377771,
    Int.negSucc 420897183691268, Int.negSucc 289708225200143, Int.ofNat 510801472257514, Int.negSucc 182654321931195, Int.negSucc 292928849528560, Int.ofNat 344975654281553, Int.ofNat 23417737342469, Int.negSucc 304188738671399,
    Int.ofNat 152525211042443, Int.ofNat 213366566083242, Int.negSucc 202229172566783, Int.negSucc 161112110047803, Int.ofNat 147765386585825, Int.ofNat 150640572188020, Int.negSucc 37547172635820, Int.negSucc 150520049355869,
    Int.negSucc 108545814243319, Int.ofNat 43592814530383, Int.ofNat 132374921323251, Int.ofNat 91141241024094, Int.ofNat 18490058891277, Int.negSucc 24687347904000, Int.negSucc 35575204646170, Int.negSucc 25654644454158,
    Int.negSucc 13402328044540, Int.negSucc 5749580479033, Int.negSucc 1943858341029, Int.negSucc 555916838447, Int.negSucc 139791113053, Int.negSucc 23939373856, Int.negSucc 5425058906, Int.negSucc 271659018
]
]

private def st_LHA_cc0_p3 : List (List Int) := [
  [
    Int.ofNat 55797087462943846990, Int.negSucc 108364716647387020130, Int.ofNat 98843137933834485435, Int.negSucc 83596965226757856147, Int.ofNat 63756970953812556948, Int.negSucc 41169984482052378833, Int.ofNat 18395181001958658629, Int.ofNat 1584590246567123556,
    Int.negSucc 15970353108306161096, Int.ofNat 22941307963735504473, Int.negSucc 22338908300731624252, Int.ofNat 15884503651745940714, Int.negSucc 6709794347845141727, Int.negSucc 1710327154662313780, Int.ofNat 6798646161492823294, Int.negSucc 7718011119033623621,
    Int.ofNat 5413125543641402029, Int.negSucc 1865085358546592009, Int.negSucc 1005017407849296264, Int.ofNat 2189784790394578240, Int.negSucc 1808704680579146012, Int.ofNat 698445327448954247, Int.ofNat 255300903373846455, Int.negSucc 606821526793150356,
    Int.ofNat 432444003308078930, Int.negSucc 82006287062648487, Int.negSucc 142586983073188504, Int.ofNat 156072011327156118, Int.negSucc 52521470931153238, Int.negSucc 36671452619245763, Int.ofNat 51908770739574436, Int.negSucc 17156923201941938,
    Int.negSucc 15427723646219841, Int.ofNat 19154941852031851, Int.negSucc 3696139660445348, Int.negSucc 8719861307713495, Int.ofNat 7822132259624527, Int.ofNat 298471098153534, Int.negSucc 5074966236857705, Int.ofNat 3176232220450841,
    Int.ofNat 1198297121268263, Int.negSucc 2884413342139948, Int.ofNat 1083782088259103, Int.ofNat 1180987917060462, Int.negSucc 1525109635381533, Int.ofNat 201634102913558, Int.ofNat 940928607452504, Int.negSucc 728015926150569,
    Int.negSucc 193297590389375, Int.ofNat 632188378375119, Int.negSucc 242823363004078, Int.negSucc 312591725360579, Int.ofNat 326726497217888, Int.ofNat 38078848919293, Int.negSucc 245564029748662, Int.ofNat 78012413766260,
    Int.ofNat 156249230177159, Int.negSucc 53584807786216, Int.negSucc 114298045062051, Int.negSucc 43112122769119, Int.ofNat 93223838541110, Int.ofNat 137579308308362, Int.negSucc 54534953161389, Int.negSucc 193233913670315,
    Int.negSucc 63521650242705, Int.ofNat 99388741014143, Int.ofNat 124117946707279, Int.ofNat 69937599849163, Int.ofNat 2476659380664, Int.negSucc 34577509382954, Int.negSucc 33937001249103, Int.negSucc 21536666100911,
    Int.negSucc 10591194949753, Int.negSucc 3965986456742, Int.negSucc 1272818066513, Int.negSucc 339412144629, Int.negSucc 66251796992, Int.negSucc 15093690522, Int.negSucc 1003615382, Int.negSucc 391345833
],
  [
    Int.negSucc 6117706396980274640, Int.ofNat 10952678708247339065, Int.negSucc 7311208824955151098, Int.ofNat 1919768967427001408, Int.ofNat 4258243596528363039, Int.negSucc 10017957675144094383, Int.ofNat 14119003388412236113, Int.negSucc 15577470601468413030,
    Int.ofNat 13981174836691297735, Int.negSucc 9709264055358028934, Int.ofNat 3924036162284659029, Int.ofNat 1736509172967627412, Int.negSucc 5704044832670557851, Int.ofNat 7057952444335252362, Int.negSucc 5866687799523016928, Int.ofNat 3105108328591297803,
    Int.negSucc 168944316285997900, Int.negSucc 1771939824720823122, Int.ofNat 2246295079016849690, Int.negSucc 1550748904788995384, Int.ofNat 426686499549356698, Int.ofNat 421720099448539641, Int.negSucc 674884606582310586, Int.ofNat 444878702052136363,
    Int.negSucc 67193713932533440, Int.negSucc 171461449770560660, Int.ofNat 186515684952723571, Int.negSucc 70024763259043682, Int.negSucc 38857357114236399, Int.ofNat 66552561222645583, Int.negSucc 29819958573076865, Int.negSucc 13913381174361390,
    Int.ofNat 26372408338014742, Int.negSucc 10676518477211363, Int.negSucc 8003751335501360, Int.ofNat 12135405994699011, Int.negSucc 3619400356453563, Int.negSucc 5024961758175077, Int.ofNat 5893661469439759, Int.negSucc 1023490217815101,
    Int.negSucc 3050777316906300, Int.ofNat 2793881050920556, Int.negSucc 20902439938041, Int.negSucc 1749642117305696, Int.ofNat 1204397459068933, Int.ofNat 275953706969358, Int.negSucc 935353096821107, Int.ofNat 447608340504542,
    Int.ofNat 299419107979639, Int.negSucc 430806680771830, Int.ofNat 104821986492682, Int.ofNat 130714850145768, Int.negSucc 192886908299485, Int.ofNat 94429868217724, Int.ofNat 79975838401259, Int.negSucc 157549630113967,
    Int.ofNat 84721000205832, Int.ofNat 124046577648997, Int.negSucc 202759612280118, Int.negSucc 88487637190361, Int.ofNat 228850490588939, Int.ofNat 93607815838447, Int.negSucc 171454226405272, Int.negSucc 150608195686607,
    Int.ofNat 3046623586970, Int.ofNat 110383505929250, Int.ofNat 121829987051714, Int.ofNat 47872055570657, Int.negSucc 18774792058709, Int.negSucc 36995193104713, Int.negSucc 31018305616154, Int.negSucc 17824600415369,
    Int.negSucc 7519209478451, Int.negSucc 2718096702011, Int.negSucc 774635369811, Int.negSucc 172062208781, Int.negSucc 39684143053, Int.negSucc 3380148176, Int.negSucc 1136973884, Int.ofNat 77199962
],
  [
    Int.negSucc 3506618331697537088, Int.ofNat 7141916863459217886, Int.negSucc 7442994516808618121, Int.ofNat 7682261932189857575, Int.negSucc 7538959608758552465, Int.ofNat 6704358727705069940, Int.negSucc 5001886491594608329, Int.ofNat 2495548939553596316,
    Int.ofNat 457945455926286677, Int.negSucc 3258377427092155194, Int.ofNat 5226621720055256310, Int.negSucc 5847292708196654871, Int.ofNat 4994823955742412977, Int.negSucc 3028460976594897547, Int.ofNat 682402929377226844, Int.ofNat 1224601507014900007,
    Int.negSucc 2130655678392705849, Int.ofNat 1950851184867772271, Int.negSucc 1058657903707665796, Int.ofNat 45993463568210183, Int.ofNat 596332118879416818, Int.negSucc 694369713723894504, Int.ofNat 399063262067115375, Int.negSucc 16029440112492904,
    Int.negSucc 208421782432679758, Int.ofNat 208734411024075430, Int.negSucc 78228134675364134, Int.negSucc 44530702897641561, Int.ofNat 80837709872714921, Int.negSucc 42397719098830141, Int.negSucc 11002756630361597, Int.ofNat 32647951709342107,
    Int.negSucc 18618871792764424, Int.negSucc 5309751567946345, Int.ofNat 15335366219207462, Int.negSucc 8178263532013135, Int.negSucc 3622859364568714, Int.ofNat 7994796511925124, Int.negSucc 3639875584023452, Int.negSucc 2508133631069599,
    Int.ofNat 4312988747961570, Int.negSucc 1575428972450647, Int.negSucc 1716088977148510, Int.ofNat 2301653809275105, Int.negSucc 592940939122258, Int.negSucc 1103009468591563, Int.ofNat 1256735296738255, Int.negSucc 140714790178649,
    Int.negSucc 751238325764317, Int.ofNat 640613905807522, Int.ofNat 32350003417656, Int.negSucc 524215330968501, Int.ofNat 358144248832914, Int.ofNat 179663327717646, Int.negSucc 405917004222657, Int.ofNat 97634630189931,
    Int.ofNat 302458058039420, Int.negSucc 202838138071949, Int.negSucc 206770392295950, Int.ofNat 155237815990826, Int.ofNat 161455123003853, Int.negSucc 32222180611400, Int.negSucc 146123912082183, Int.negSucc 123969176660142,
    Int.ofNat 36014263008981, Int.ofNat 146354109580605, Int.ofNat 99891872561439, Int.ofNat 16863605271781, Int.negSucc 28091335778077, Int.negSucc 38990307215547, Int.negSucc 27097730581746, Int.negSucc 13199691993591,
    Int.negSucc 5402854601913, Int.negSucc 1661765467893, Int.negSucc 419488525884, Int.negSucc 98716171418, Int.negSucc 10494426704, Int.negSucc 3133874147, Int.ofNat 186771158, Int.negSucc 69877326
],
  [
    Int.negSucc 7427055607756550, Int.ofNat 108333673598039772, Int.negSucc 396772427251135230, Int.ofNat 895351201902612176, Int.negSucc 1601768917519115631, Int.ofNat 2465540434655516281, Int.negSucc 3364065238251868993, Int.ofNat 4103095938765397983,
    Int.negSucc 4452917984380181105, Int.ofNat 4221381633024789727, Int.negSucc 3342180078846322626, Int.ofNat 1941000141938865139, Int.negSucc 335145155571070200, Int.negSucc 1053756016956246172, Int.ofNat 1854430645701898301, Int.negSucc 1901334325518322055,
    Int.ofNat 1310873114209260165, Int.negSucc 427776736856381590, Int.negSucc 338974858605107867, Int.ofNat 706542923200035232, Int.negSucc 631500126851650177, Int.ofNat 287567086425592229, Int.ofNat 67287575900254105, Int.negSucc 245868254295022810,
    Int.ofNat 214918847001171158, Int.negSucc 70563083979334375, Int.negSucc 57083220153951640, Int.ofNat 94274933409072871, Int.negSucc 52049928886672487, Int.negSucc 9432215430061188, Int.ofNat 38840287663768791, Int.negSucc 26969185394709213,
    Int.negSucc 1357992888553582, Int.ofNat 17684838218953582, Int.negSucc 13348292391488512, Int.negSucc 537323418202949, Int.ofNat 8971083670967878, Int.negSucc 6608591437517640, Int.negSucc 699292752052527, Int.ofNat 4843649668185661,
    Int.negSucc 3243280578255407, Int.negSucc 817029763190272, Int.ofNat 2743252211365743, Int.negSucc 1464911577004454, Int.negSucc 762615108686045, Int.ofNat 1571967175529021, Int.negSucc 580647501456479, Int.negSucc 686391714305797,
    Int.ofNat 862188972426699, Int.negSucc 91275967135584, Int.negSucc 539581865745748, Int.ofNat 373689097146135, Int.ofNat 131378012971936, Int.negSucc 316476904454845, Int.ofNat 84734175926148, Int.ofNat 176574968118342,
    Int.negSucc 86004208681333, Int.negSucc 91331676469002, Int.negSucc 30195377354291, Int.ofNat 58020124836352, Int.ofNat 147970901883272, Int.negSucc 30105949021070, Int.negSucc 213850877481799, Int.negSucc 75664519297329,
    Int.ofNat 115391609123325, Int.ofNat 133981893190382, Int.ofNat 70252723474238, Int.negSucc 1005769791203, Int.negSucc 40297345186667, Int.negSucc 36474572383270, Int.negSucc 21331409837694, Int.negSucc 9964781051307,
    Int.negSucc 3348956978070, Int.negSucc 960102228731, Int.negSucc 232550222553, Int.negSucc 30254973701, Int.negSucc 8209682548, Int.ofNat 403671689, Int.negSucc 196071734, Int.ofNat 31731527
],
  [
    Int.ofNat 1583954967462253848, Int.negSucc 3173811388699243854, Int.ofNat 3184592509265675981, Int.negSucc 3178727542986813324, Int.ofNat 3118799056428279908, Int.negSucc 2953474182103224397, Int.ofNat 2626449207650043321, Int.negSucc 2095019523498427082,
    Int.ofNat 1355348876538646630, Int.negSucc 466108800402618587, Int.negSucc 443937469639799989, Int.ofNat 1196616504248126791, Int.negSucc 1616866771729797944, Int.ofNat 1601996018288442598, Int.negSucc 1177907300393497883, Int.ofNat 508079043970285404,
    Int.ofNat 160290880810558770, Int.negSucc 596456067373789662, Int.ofNat 685258669780042828, Int.negSucc 471566030870641146, Int.ofNat 124009066227318945, Int.ofNat 162705972514585797, Int.negSucc 268826122917869076, Int.ofNat 197147430340252452,
    Int.negSucc 44241301852887724, Int.negSucc 76306140862909280, Int.ofNat 104503713592909496, Int.negSucc 55614049460597195, Int.negSucc 11438030853635592, Int.ofNat 45123719913534371, Int.negSucc 34031668981803720, Int.ofNat 2039276394773180,
    Int.ofNat 19864706355025262, Int.negSucc 18538649359898169, Int.ofNat 3145409603992640, Int.ofNat 9374954463564881, Int.negSucc 9903247119893651, Int.ofNat 2077001353999937, Int.ofNat 4722309205624466, Int.negSucc 5179866941632199,
    Int.ofNat 1041014949426999, Int.ofNat 2551095355526124, Int.negSucc 2625685453170408, Int.ofNat 340799470077900, Int.ofNat 1415853635706382, Int.negSucc 1259413888191071, Int.ofNat 24451987911721, Int.ofNat 801952799699599,
    Int.negSucc 554791169517681, Int.negSucc 113678927308090, Int.ofNat 360089039628151, Int.negSucc 234111206746147, Int.negSucc 6095726873217, Int.ofNat 206449728120118, Int.negSucc 188912309708197, Int.negSucc 4370539666936,
    Int.ofNat 203932198559667, Int.negSucc 180925876208185, Int.negSucc 153381336890149, Int.ofNat 248121359582815, Int.ofNat 123961203775473, Int.negSucc 200466671117265, Int.negSucc 161841884646060, Int.ofNat 19918131244575,
    Int.ofNat 121122664670561, Int.ofNat 127701555407768, Int.ofNat 45199249097127, Int.negSucc 28183837134524, Int.negSucc 41745229337914, Int.negSucc 31436450264534, Int.negSucc 16969586316364, Int.negSucc 6333090666966,
    Int.negSucc 2062176069522, Int.negSucc 519153658990, Int.negSucc 81406820452, Int.negSucc 20471373860, Int.ofNat 743818101, Int.negSucc 522584292, Int.ofNat 89851472, Int.negSucc 10767087
],
  [
    Int.negSucc 474994393867390770, Int.ofNat 914790541638030445, Int.negSucc 808388821227948778, Int.ofNat 629240883872914803, Int.negSucc 377537814669120065, Int.ofNat 59676470968731219, Int.ofNat 306141008312677571, Int.negSucc 684454864096272191,
    Int.ofNat 1021083851746513059, Int.negSucc 1248740359020506115, Int.ofNat 1303100003462308044, Int.negSucc 1146249584253428836, Int.ofNat 790981530074560082, Int.negSucc 311736485578661035, Int.negSucc 167417183327311242, Int.ofNat 512032932059521514,
    Int.negSucc 629304516030592497, Int.ofNat 510517110555166076, Int.negSucc 237540086786029479, Int.negSucc 53698394226014419, Int.ofNat 238099101242325742, Int.negSucc 259659422382161567, Int.ofNat 150427941883991945, Int.negSucc 926531583051262,
    Int.negSucc 98856982676489910, Int.ofNat 108815741073280413, Int.negSucc 51139779863054842, Int.negSucc 17946828159680667, Int.ofNat 51363378126901972, Int.negSucc 38860216889597162, Int.ofNat 3930617533257789, Int.ofNat 21803485497015999,
    Int.negSucc 22858016785431595, Int.ofNat 6482707626858288, Int.ofNat 9337621768062864, Int.negSucc 12663273885503192, Int.ofNat 4899830616333603, Int.ofNat 4244028222447086, Int.negSucc 6917712828416708, Int.ofNat 3041935460847917,
    Int.ofNat 2074472368603433, Int.negSucc 3804042334637985, Int.ofNat 1699333983512066, Int.ofNat 1157744493839545, Int.negSucc 2054706658223668, Int.ofNat 918659185345521, Int.ofNat 701276275851407, Int.negSucc 1194426525897909,
    Int.ofNat 422534250325398, Int.ofNat 472232552031722, Int.negSucc 695296728694344, Int.ofNat 210126149136183, Int.ofNat 401077347130085, Int.negSucc 464406461873361, Int.negSucc 12563386497991, Int.ofNat 406396936580187,
    Int.negSucc 201071084028098, Int.negSucc 271632325758114, Int.ofNat 197567993335209, Int.ofNat 181351349142807, Int.negSucc 70063647116378, Int.negSucc 152441316513043, Int.negSucc 113633766154619, Int.ofNat 46541012699302,
    Int.ofNat 164092232961664, Int.ofNat 100838815400024, Int.ofNat 3257782331282, Int.negSucc 36534825319215, Int.negSucc 41556785812007, Int.negSucc 26476820486154, Int.negSucc 11215949607801, Int.negSucc 4153057812359,
    Int.negSucc 1098780671538, Int.negSucc 205176274886, Int.negSucc 48656706402, Int.ofNat 1011524190, Int.negSucc 1324779894, Int.ofNat 242357130, Int.negSucc 30048808, Int.ofNat 2720762
],
  [
    Int.negSucc 386819691493485630, Int.ofNat 785368788465028439, Int.negSucc 818196707327869767, Int.ofNat 865360244726823915, Int.negSucc 915045059225660727, Int.ofNat 950850777376287980, Int.negSucc 952367845694558411, Int.ofNat 898292862602005319,
    Int.negSucc 771188964421943514, Int.ofNat 565022085228108842, Int.negSucc 292434677867607780, Int.negSucc 10730391066606789, Int.ofNat 288666367294942054, Int.negSucc 478698296095600429, Int.ofNat 532644230694075813, Int.negSucc 439049471742300075,
    Int.ofNat 234553870746177119, Int.ofNat 4103402369793906, Int.negSucc 189053979598210244, Int.ofNat 258657260895954724, Int.negSucc 205394673370429549, Int.ofNat 76873167694842394, Int.ofNat 51420931524897116, Int.negSucc 117284396938949347,
    Int.ofNat 102723719957209264, Int.negSucc 36633729276517991, Int.negSucc 29797512225090275, Int.ofNat 57596147797393722, Int.negSucc 40983617878461919, Int.ofNat 3431841433972081, Int.ofNat 24276265488215866, Int.negSucc 26521346566081077,
    Int.ofNat 9467418271546182, Int.ofNat 8888193745053729, Int.negSucc 14719484339426339, Int.ofNat 7637997195211431, Int.ofNat 3047157102210689, Int.negSucc 7902844528118645, Int.ofNat 4853037492354068, Int.ofNat 1106684925859627,
    Int.negSucc 4292703145285345, Int.ofNat 2853874461626200, Int.ofNat 597884099913317, Int.negSucc 2407052339264185, Int.ofNat 1560277282898023, Int.ofNat 425352666693604, Int.negSucc 1444196069671146, Int.ofNat 793713825311166,
    Int.ofNat 426651109981004, Int.negSucc 863949753393686, Int.ofNat 288524471645161, Int.ofNat 388044450875297, Int.negSucc 438136035724258, Int.ofNat 23216933308515, Int.ofNat 290627766195281, Int.negSucc 143762238744702,
    Int.negSucc 132198117720819, Int.ofNat 41161150002885, Int.ofNat 54023028078560, Int.ofNat 114347395765546, Int.negSucc 26763634412254, Int.negSucc 225413457801649, Int.negSucc 70146538311042, Int.ofNat 151144256557066,
    Int.ofNat 143556305671561, Int.ofNat 54975359906493, Int.negSucc 14046655021591, Int.negSucc 47707879469493, Int.negSucc 37362332419165, Int.negSucc 18544712097216, Int.negSucc 7830027862264, Int.negSucc 2205117678039,
    Int.negSucc 485658054767, Int.negSucc 110371475327, Int.ofNat 244791547, Int.negSucc 3198629021, Int.ofNat 623656083, Int.negSucc 79981173, Int.ofNat 7415742, Int.negSucc 538877
],
  [
    Int.ofNat 243295081446375566, Int.negSucc 478632079081241080, Int.ofNat 453883079777647973, Int.negSucc 410198630654282919, Int.ofNat 344630713502349958, Int.negSucc 254904532415602629, Int.ofNat 140922106137753918, Int.negSucc 7051454152037085,
    Int.negSucc 136206154909081906, Int.ofNat 271234622991656145, Int.negSucc 374911500068140765, Int.ofNat 423095474206401766, Int.negSucc 398312253444836867, Int.ofNat 298449397200713506, Int.negSucc 142691562740642773, Int.negSucc 29350103767925514,
    Int.ofNat 168320021556397642, Int.negSucc 232671615871623403, Int.ofNat 207139227964084082, Int.negSucc 111177846806173422, Int.negSucc 7793808005242145, Int.ofNat 96307375935742562, Int.negSucc 120423119077928293, Int.ofNat 81364659945347215,
    Int.negSucc 11871408104211584, Int.negSucc 45237329198152392, Int.ofNat 61764651409028299, Int.negSucc 38426602292000373, Int.negSucc 988532278589101, Int.ofNat 28304811000439076, Int.negSucc 29582678632644412, Int.ofNat 11268642147335034,
    Int.ofNat 9063879276736305, Int.negSucc 16873506606317488, Int.ofNat 10387416975974764, Int.ofNat 1499300052190308, Int.negSucc 8545911951398642, Int.ofNat 6870059174060413, Int.negSucc 487748153992949, Int.negSucc 4183050099228851,
    Int.ofNat 4010284133613613, Int.negSucc 620084650019657, Int.negSucc 2158299803421434, Int.ofNat 2171418151653323, Int.negSucc 331796081532135, Int.negSucc 1149020078184591, Int.ofNat 1136976463067166, Int.negSucc 104018674981038,
    Int.negSucc 670074258509123, Int.ofNat 496163686385351, Int.ofNat 13776590996509, Int.negSucc 257350087007813, Int.ofNat 250992730968690, Int.negSucc 68567302034061, Int.negSucc 138618818136857, Int.ofNat 209417595738498,
    Int.negSucc 98957352846810, Int.negSucc 196677250638685, Int.ofNat 246415095833816, Int.ofNat 146491874846301, Int.negSucc 250261964508074, Int.negSucc 170186291592747, Int.ofNat 72994949806393, Int.ofNat 144116115480128,
    Int.ofNat 118628223584472, Int.ofNat 29146411929874, Int.negSucc 43956719282424, Int.negSucc 46568677943577, Int.negSucc 28487540141259, Int.negSucc 13784791829557, Int.negSucc 4195648578759, Int.negSucc 1081613301377,
    Int.negSucc 239206448516, Int.negSucc 4717542336, Int.negSucc 7363709852, Int.ofNat 1532696452, Int.negSucc 203204874, Int.ofNat 19283461, Int.negSucc 1430048, Int.ofNat 87047
]
]

private def st_LHA_cc0_p4 : List (List Int) := [
  [
    Int.ofNat 83591890869084905, Int.negSucc 172466645196186955, Int.ofNat 187972547002604203, Int.negSucc 212015756583207762, Int.ofNat 241921432726762169, Int.negSucc 273171426499908812, Int.ofNat 299845040869293288, Int.negSucc 314238087273297342,
    Int.ofNat 308337484290248530, Int.negSucc 274950507017220588, Int.ofNat 210837499302035980, Int.negSucc 118942129899292941, Int.ofNat 10877966303100241, Int.ofNat 93910843055809848, Int.negSucc 171619764696600048, Int.ofNat 201628826735757952,
    Int.negSucc 174993072251560788, Int.ofNat 100574236909871528, Int.negSucc 4855979935871299, Int.negSucc 77083580220533786, Int.ofNat 115514914308551414, Int.negSucc 100254466558016480, Int.ofNat 45161065667633537, Int.ofNat 18474295135166216,
    Int.negSucc 58891003846904118, Int.ofNat 60240587672864793, Int.negSucc 29627345755777440, Int.negSucc 9398800361131289, Int.ofNat 32999565812901867, Int.negSucc 30876006974618749, Int.ofNat 10595014310197461, Int.ofNat 10669046959654838,
    Int.negSucc 19070591480137137, Int.ofNat 12425189101598574, Int.ofNat 667335037175982, Int.negSucc 9402963468992904, Int.ofNat 8874810098989214, Int.negSucc 2075673131685881, Int.negSucc 4146193364639866, Int.ofNat 5294401768428145,
    Int.negSucc 2085993924678378, Int.negSucc 1751232927885589, Int.ofNat 2985690512118821, Int.negSucc 1399410683457459, Int.negSucc 742995308800848, Int.ofNat 1617697081454209, Int.negSucc 912172500833227, Int.negSucc 389361755658121,
    Int.ofNat 924090093215078, Int.negSucc 516984798098077, Int.negSucc 184735217525922, Int.ofNat 593187812823739, Int.negSucc 371377089663949, Int.negSucc 213392984959893, Int.ofNat 491806155134016, Int.negSucc 143681916184072,
    Int.negSucc 372367204487380, Int.ofNat 253915636481732, Int.ofNat 232683907593793, Int.negSucc 160195049377833, Int.negSucc 180398405483830, Int.negSucc 58168957158584, Int.ofNat 81643151848560, Int.ofNat 174850155988366,
    Int.ofNat 88084128270156, Int.negSucc 23675426703388, Int.negSucc 48718923138794, Int.negSucc 40341946975841, Int.negSucc 22569444882279, Int.negSucc 7564882187540, Int.negSucc 2269198493223, Int.negSucc 495822873536,
    Int.negSucc 22504994047, Int.negSucc 16180948043, Int.ofNat 3601165699, Int.negSucc 493251292, Int.ofNat 47858775, Int.negSucc 3609362, Int.ofNat 220766, Int.negSucc 10900
],
  [
    Int.negSucc 97713495080803443, Int.ofNat 193680942737537048, Int.negSucc 188126332414739578, Int.ofNat 177790440840693737, Int.negSucc 161272136461351608, Int.ofNat 136930999879659407, Int.negSucc 103485773833820009, Int.ofNat 60500759303110578,
    Int.negSucc 9387485376871179, Int.negSucc 46144176494837577, Int.ofNat 99411927525176336, Int.negSucc 141610545863271224, Int.ofNat 162983037167714949, Int.negSucc 156107457968346747, Int.ofNat 118781875213465611, Int.negSucc 57259323931951336,
    Int.negSucc 13879186052411607, Int.ofNat 74524835399923187, Int.negSucc 106018617263018900, Int.ofNat 98765431420457427, Int.negSucc 57582880693091074, Int.ofNat 1063266769789172, Int.ofNat 46233094455276290, Int.negSucc 64927265187244521,
    Int.ofNat 50555435185806157, Int.negSucc 15101478164533118, Int.negSucc 20117353657419707, Int.ofNat 36753998496279517, Int.negSucc 29527487436387467, Int.ofNat 7430502198783293, Int.ofNat 13372542990023382, Int.negSucc 20670383850298961,
    Int.ofNat 13210366017318468, Int.ofNat 720151581641656, Int.negSucc 10274537636589503, Int.ofNat 10213843491879219, Int.negSucc 3141086841488804, Int.negSucc 4177010123056470, Int.ofNat 6284283925036410, Int.negSucc 3164715896065307,
    Int.negSucc 1401842255541762, Int.ofNat 3605870790466371, Int.negSucc 2277172624718626, Int.negSucc 455135449608062, Int.ofNat 1996422767017755, Int.negSucc 1486489113952900, Int.negSucc 170196080323869, Int.ofNat 1227561503046681,
    Int.negSucc 878485833794784, Int.negSucc 187926635167483, Int.ofNat 773197831839769, Int.negSucc 442068221646919, Int.negSucc 223823831609386, Int.ofNat 487577236239277, Int.negSucc 140846973271628, Int.negSucc 290618640386208,
    Int.ofNat 158460455375934, Int.ofNat 124363620740298, Int.ofNat 8425531590477, Int.negSucc 62925457552214, Int.negSucc 198030908050845, Int.negSucc 36940807550314, Int.ofNat 197096003580888, Int.ofNat 145753518011389,
    Int.ofNat 17774079748880, Int.negSucc 36753413478434, Int.negSucc 51974346230795, Int.negSucc 34144736952528, Int.negSucc 12913397522960, Int.negSucc 4487422750148, Int.negSucc 983800157657, Int.negSucc 73945171378,
    Int.negSucc 33972602518, Int.ofNat 8097588390, Int.negSucc 1145288045, Int.ofNat 113621940, Int.negSucc 8733741, Int.ofNat 544924, Int.negSucc 27930, Int.ofNat 1083
],
  [
    Int.negSucc 23377017027461223, Int.ofNat 48837822479898229, Int.negSucc 55008981143477577, Int.ofNat 64883254461749288, Int.negSucc 77780539439006110, Int.ofNat 92500926117692399, Int.negSucc 107249979705577359, Int.ofNat 119534086200067217,
    Int.negSucc 126243045527032659, Int.ofNat 124065036402295759, Int.negSucc 110080400330270961, Int.ofNat 82955358638579886, Int.negSucc 43851243871906350, Int.negSucc 2441944051213938, Int.ofNat 47874290516923955, Int.negSucc 82157221156675614,
    Int.ofNat 96007209843425708, Int.negSucc 84446420119231662, Int.ofNat 50134412738171905, Int.negSucc 3805849767692729, Int.negSucc 38594710977531469, Int.ofNat 61810604610930842, Int.negSucc 58303499941732560, Int.ofNat 31779053956217526,
    Int.ofNat 3684464404698930, Int.negSucc 30964773863860090, Int.ofNat 38232098696870121, Int.negSucc 25078402642334783, Int.ofNat 1956472515601744, Int.ofNat 16955486395275823, Int.negSucc 21820864946728232, Int.ofNat 12938053321318793,
    Int.ofNat 1393926585851524, Int.negSucc 11126193267215767, Int.ofNat 11104521066274492, Int.negSucc 3900012086783451, Int.negSucc 3949571706651761, Int.ofNat 6839850885411935, Int.negSucc 4017963198996931, Int.negSucc 846145278214731,
    Int.ofNat 3684585998609035, Int.negSucc 2885051074626550, Int.ofNat 49710874127556, Int.ofNat 1950991287901340, Int.negSucc 1752138778835182, Int.ofNat 188074516302939, Int.ofNat 1065695380917749, Int.negSucc 1026406530027112,
    Int.ofNat 39441984799384, Int.ofNat 620169424777663, Int.negSucc 429991133256337, Int.negSucc 4768231484403, Int.ofNat 234954916598544, Int.negSucc 211535929949105, Int.ofNat 40828891640372, Int.ofNat 56445735662807,
    Int.negSucc 156788329613433, Int.ofNat 170577578572348, Int.ofNat 139985076202372, Int.negSucc 286022255188605, Int.negSucc 165845983648912, Int.ofNat 162000545672521, Int.ofNat 174552008931027, Int.ofNat 79410403088893,
    Int.negSucc 4200816242382, Int.negSucc 59428114654133, Int.negSucc 47223593082602, Int.negSucc 20838346745004, Int.negSucc 8364659752658, Int.negSucc 1870077080770, Int.negSucc 204661013492, Int.negSucc 68215790633,
    Int.ofNat 17441030663, Int.negSucc 2545697000, Int.ofNat 258140424, Int.negSucc 20225552, Int.ofNat 1290774, Int.negSucc 70386, Int.ofNat 3954, Int.negSucc 434
],
  [
    Int.ofNat 44311681070253951, Int.negSucc 88067422456389440, Int.ofNat 86387715947493872, Int.negSucc 83086173590406347, Int.ofNat 77674452701606523, Int.negSucc 69299962984890377, Int.ofNat 57299519505105420, Int.negSucc 41027418195008833,
    Int.ofNat 20476185418360811, Int.ofNat 3658719820190663, Int.negSucc 29496763490617923, Int.ofNat 53937911856004273, Int.negSucc 72908141442156088, Int.ofNat 81912619547988632, Int.negSucc 77546846863504161, Int.ofNat 58568438912502604,
    Int.negSucc 27749404119995527, Int.negSucc 8449498819989584, Int.ofNat 40325664841298472, Int.negSucc 58530994506057162, Int.ofNat 57069032452343199, Int.negSucc 36880984136236532, Int.ofNat 6041245347388526, Int.ofNat 22934778476912497,
    Int.negSucc 38284176564300379, Int.ofNat 34954233581577986, Int.negSucc 16540309232713161, Int.negSucc 6054536849331855, Int.ofNat 21147260321056038, Int.negSucc 22245465997875904, Int.ofNat 11259409468624760, Int.ofNat 3294062155591993,
    Int.negSucc 12483069046998959, Int.ofNat 11984784575623793, Int.negSucc 4329910785994396, Int.negSucc 3954958826849552, Int.ofNat 7460288044558871, Int.negSucc 5039560396427286, Int.negSucc 122299882931448, Int.ofNat 3651984656541163,
    Int.negSucc 3570030086908963, Int.ofNat 933894201433728, Int.ofNat 1631328647586308, Int.negSucc 2110092473271003, Int.ofNat 844936915629843, Int.ofNat 613127941864780, Int.negSucc 1194223503666034, Int.ofNat 613326913760505,
    Int.ofNat 273343705973123, Int.negSucc 586312002925149, Int.ofNat 415426234653040, Int.negSucc 8014525434808, Int.negSucc 399543197937501, Int.ofNat 405481567826884, Int.ofNat 25917724508400, Int.negSucc 442958605944313,
    Int.ofNat 249529775002028, Int.ofNat 307130205255425, Int.negSucc 277479927406170, Int.negSucc 231463626820492, Int.ofNat 63028934194718, Int.ofNat 145746825086919, Int.ofNat 151533254672963, Int.ofNat 50867451158475,
    Int.negSucc 57054579702421, Int.negSucc 58569879004047, Int.negSucc 31715236683762, Int.negSucc 14686914333459, Int.negSucc 3407909176277, Int.negSucc 506546256420, Int.negSucc 131122216326, Int.ofNat 36012108327,
    Int.negSucc 5421022984, Int.ofNat 561581850, Int.negSucc 44784674, Int.ofNat 2892085, Int.negSucc 153337, Int.ofNat 5965, Int.ofNat 146, Int.negSucc 134
],
  [
    Int.ofNat 10160851013662868, Int.negSucc 21370684014224724, Int.ofNat 24307864968542457, Int.negSucc 29205053080713932, Int.ofNat 35653788690493111, Int.negSucc 43431326737665269, Int.ofNat 51688482879610690, Int.negSucc 59640124233993123,
    Int.ofNat 65787320710167162, Int.negSucc 68745926159830240, Int.ofNat 66688553547431932, Int.negSucc 58423832297749298, Int.ofNat 43205581111259128, Int.negSucc 21881173265057668, Int.negSucc 3219127898800070, Int.ofNat 27898281279219235,
    Int.negSucc 46940421661207789, Int.ofNat 55396941432884348, Int.negSucc 50230440819277772, Int.ofNat 32261730302528333, Int.negSucc 6333120294451803, Int.negSucc 19181128314351409, Int.ofNat 35707488496751833, Int.negSucc 37532837012013201,
    Int.ofNat 24897653120976287, Int.negSucc 4149422200074094, Int.negSucc 15073258117265119, Int.ofNat 24210622128744003, Int.negSucc 20390947931363242, Int.ofNat 7363338082578053, Int.ofNat 6731604727699877, Int.negSucc 14174430832761335,
    Int.ofNat 12223459075670606, Int.negSucc 3775893912730877, Int.negSucc 4835473077773732, Int.ofNat 8332926800507751, Int.negSucc 5834580902305599, Int.ofNat 218633265874659, Int.ofNat 4021235560690973, Int.negSucc 4367768639056850,
    Int.ofNat 1712876982766556, Int.ofNat 1465819904693786, Int.negSucc 2693815270795580, Int.ofNat 1562610352932144, Int.ofNat 323898477220937, Int.negSucc 1491274188164633, Int.ofNat 1218440570205196, Int.ofNat 1568342768425,
    Int.negSucc 887860705906866, Int.ofNat 806299122763487, Int.negSucc 63014847351146, Int.negSucc 587945592091722, Int.ofNat 565411801370180, Int.ofNat 42066942975838, Int.negSucc 530074035009505, Int.ofNat 235639486782149,
    Int.ofNat 303747792472373, Int.negSucc 173859749674330, Int.negSucc 169143590064532, Int.negSucc 79922536414050, Int.ofNat 45868373785150, Int.ofNat 215307134718602, Int.ofNat 121266450131574, Int.negSucc 38516482046135,
    Int.negSucc 62608823373561, Int.negSucc 45365633788210, Int.negSucc 24253223169639, Int.negSucc 5957380910972, Int.negSucc 1150972708881, Int.negSucc 241489748032, Int.ofNat 71336137367, Int.negSucc 11067714975,
    Int.ofNat 1170971101, Int.negSucc 95083402, Int.ofNat 6246724, Int.negSucc 338915, Int.ofNat 14681, Int.negSucc 278, Int.negSucc 76, Int.ofNat 22
],
  [
    Int.negSucc 28103550423295881, Int.ofNat 56034774918800968, Int.negSucc 55409211261209099, Int.ofNat 54180254844452366, Int.negSucc 51982749888276103, Int.ofNat 48461447820950484, Int.negSucc 43088728467952947, Int.ofNat 35508032005614074,
    Int.negSucc 25348293878436018, Int.ofNat 12725772504973307, Int.ofNat 1976434012370983, Int.negSucc 17535289146425854, Int.ofNat 32293962474756785, Int.negSucc 43820023736740136, Int.ofNat 49732960312506784, Int.negSucc 47922992145478229,
    Int.ofNat 37676639136574824, Int.negSucc 20161192761134744, Int.negSucc 1217798669498604, Int.ofNat 21212712836685529, Int.negSucc 34348247387344087, Int.ofNat 36470587642648009, Int.negSucc 27080918044029510, Int.ofNat 9589295591748152,
    Int.ofNat 9192189057390017, Int.negSucc 21924280241381505, Int.ofNat 23987366985864094, Int.negSucc 15447395374516638, Int.ofNat 1549950673327357, Int.ofNat 10592979720354063, Int.negSucc 15179964340800908, Int.ofNat 11068541677216112,
    Int.negSucc 2031576308950622, Int.negSucc 6224346926490380, Int.ofNat 8976315844156754, Int.negSucc 5836874744338491, Int.negSucc 60125081653888, Int.ofNat 4544137781633389, Int.negSucc 4896761988653635, Int.ofNat 1972944743643661,
    Int.ofNat 1523859528596380, Int.negSucc 3111624659850612, Int.ofNat 1999827631706702, Int.ofNat 270293525173551, Int.negSucc 1712835386651421, Int.ofNat 1491822033110007, Int.negSucc 137455065513894, Int.negSucc 1021453482199114,
    Int.ofNat 973696503716696, Int.negSucc 46408002159870, Int.negSucc 595431141704115, Int.ofNat 489304539952050, Int.negSucc 8696953403628, Int.negSucc 343361021282102, Int.ofNat 195724079905262, Int.ofNat 79188911190113,
    Int.negSucc 27776051392426, Int.ofNat 29798997318402, Int.negSucc 223012055717554, Int.negSucc 106885443605170, Int.ofNat 246822849252852, Int.ofNat 187863073863835, Int.ofNat 1210805028024, Int.negSucc 51861460831393,
    Int.negSucc 60655483119302, Int.negSucc 37563050003609, Int.negSucc 9995058013182, Int.negSucc 2434802684450, Int.negSucc 426531296615, Int.ofNat 135660956513, Int.negSucc 21678126252, Int.ofNat 2341649771,
    Int.negSucc 193580311, Int.ofNat 12946794, Int.negSucc 727795, Int.ofNat 40636, Int.negSucc 5173, Int.ofNat 1730, Int.negSucc 632, Int.ofNat 202
],
  [
    Int.negSucc 1537854773245121, Int.ofNat 3708196870376211, Int.negSucc 5605321348271068, Int.ofNat 8731562386135301, Int.negSucc 13033144417446692, Int.ofNat 18336971359952609, Int.negSucc 24413051948028840, Int.ofNat 30772818945719081,
    Int.negSucc 36859877843712949, Int.ofNat 41744619403163998, Int.negSucc 44556962741319547, Int.ofNat 44125077901604482, Int.negSucc 39754908840633931, Int.ofNat 30853016316489498, Int.negSucc 17967476908696060, Int.ofNat 2252853319620044,
    Int.ofNat 13722089424684483, Int.negSucc 27006421036790309, Int.ofNat 34350992120432435, Int.negSucc 33636410891228789, Int.ofNat 24663816543753678, Int.negSucc 9617538479028211, Int.negSucc 6862979798020857, Int.ofNat 19646846263513124,
    Int.negSucc 24252976426258644, Int.ofNat 19624915725012802, Int.negSucc 8092748127102161, Int.negSucc 4976128534481047, Int.ofNat 13734946972979230, Int.negSucc 14897089644130391, Int.ofNat 8751020775470974, Int.ofNat 415650207841261,
    Int.negSucc 7523610589623998, Int.ofNat 9137112914892588, Int.negSucc 5284079869427641, Int.negSucc 636867537163368, Int.ofNat 4828888728403773, Int.negSucc 5058321871543393, Int.ofNat 1998925264440028, Int.ofNat 1530760168078175,
    Int.negSucc 3141377200397334, Int.ofNat 2199700968788433, Int.ofNat 93368478569295, Int.negSucc 1662499353488930, Int.ofNat 1515732136866515, Int.negSucc 337717161539540, Int.negSucc 790198821993068, Int.ofNat 971720499623240,
    Int.negSucc 226259757866398, Int.negSucc 367457500262508, Int.ofNat 382092067103085, Int.negSucc 215322365000639, Int.negSucc 13538507799217, Int.ofNat 215940118036950, Int.negSucc 275678022025535, Int.ofNat 87413251178616,
    Int.ofNat 292081477794070, Int.negSucc 315984390633600, Int.negSucc 257378101084378, Int.ofNat 225638129050328, Int.ofNat 221440490655003, Int.ofNat 63177871967331, Int.negSucc 18684897927297, Int.negSucc 75137148965700,
    Int.negSucc 54310659307839, Int.negSucc 16101398695112, Int.negSucc 4836031173596, Int.negSucc 723168389020, Int.ofNat 247833071749, Int.negSucc 40760308911, Int.ofNat 4493919701, Int.negSucc 378180048,
    Int.ofNat 25708566, Int.negSucc 1452717, Int.ofNat 68693, Int.negSucc 1489, Int.negSucc 1047, Int.ofNat 659, Int.negSucc 303, Int.ofNat 112
],
  [
    Int.ofNat 19895737172792172, Int.negSucc 39877448197680663, Int.ofNat 39884473604452008, Int.negSucc 39899353987163345, Int.ofNat 39517499306459027, Int.negSucc 38662765900331026, Int.ofNat 36817381244333502, Int.negSucc 33796796656181640,
    Int.ofNat 29113231944093469, Int.negSucc 22663624902613922, Int.ofNat 14312956795334286, Int.negSucc 4396891920944984, Int.negSucc 6432261465332708, Int.ofNat 17088757376036483, Int.negSucc 26008093255101125, Int.ofNat 31668958043023909,
    Int.negSucc 32452979336031996, Int.ofNat 27809533003450922, Int.negSucc 17886695924549790, Int.ofNat 4685693183257659, Int.ofNat 8999859086945703, Int.negSucc 19461473444355331, Int.ofNat 23774749903156068, Int.negSucc 20666379113470673,
    Int.ofNat 11243873282742771, Int.ofNat 819118179246841, Int.negSucc 11100933453814345, Int.ofNat 15589834319558200, Int.negSucc 13096631606868843, Int.ofNat 5435707713659185, Int.ofNat 3351269880309153, Int.negSucc 8859215910549291,
    Int.ofNat 8996872335541613, Int.negSucc 4510125179502577, Int.negSucc 1421848351901701, Int.ofNat 5179646420396204, Int.negSucc 5180523476040628, Int.ofNat 2131914265617420, Int.ofNat 1486498581261649, Int.negSucc 3174739890542408,
    Int.ofNat 2466647856702484, Int.negSucc 337677386795663, Int.negSucc 1496096878451740, Int.ofNat 1688359273783915, Int.negSucc 727221366540263, Int.negSucc 411417526180202, Int.ofNat 1022438755033774, Int.negSucc 671337102963571,
    Int.negSucc 51057430381000, Int.ofNat 463142235440342, Int.negSucc 535946156687251, Int.ofNat 225034445269845, Int.ofNat 320161249131091, Int.negSucc 571195093752321, Int.ofNat 127868991183223, Int.ofNat 485276463089542,
    Int.negSucc 328236561063202, Int.negSucc 328655350732457, Int.ofNat 145031068215904, Int.ofNat 191206026772751, Int.ofNat 142046310572676, Int.ofNat 41556664919878, Int.negSucc 84911351327522, Int.negSucc 72733868927311,
    Int.negSucc 24913779153852, Int.negSucc 9068771198435, Int.negSucc 1178111422447, Int.ofNat 435185063711, Int.negSucc 73610619937, Int.ofNat 8280979744, Int.negSucc 709280415, Int.ofNat 49019857,
    Int.negSucc 2810906, Int.ofNat 130084, Int.ofNat 1220, Int.negSucc 4674, Int.ofNat 2608, Int.negSucc 1144, Int.ofNat 420, Int.negSucc 136
]
]

private def st_LHA_cc0_p5 : List (List Int) := [
  [
    Int.negSucc 5188473478987514, Int.ofNat 10013728061990615, Int.negSucc 8753315246223125, Int.ofNat 6744726058110097, Int.negSucc 3805338613170312, Int.ofNat 121632614358656, Int.ofNat 4423053608083096, Int.negSucc 9492634482080346,
    Int.ofNat 15012092928127057, Int.negSucc 20375920963451180, Int.ofNat 25213484016298874, Int.negSucc 28647172564061637, Int.ofNat 30101671798241537, Int.negSucc 28756630669328339, Int.ofNat 24316564623159130, Int.negSucc 16760769506828811,
    Int.ofNat 6813461124388191, Int.ofNat 4099725905198740, Int.negSucc 14089858629848032, Int.ofNat 20881939732535150, Int.negSucc 22878385429724819, Int.ofNat 19226720196021385, Int.negSucc 10898819641223327, Int.ofNat 178062298490843,
    Int.ofNat 9582507999236610, Int.negSucc 15156149554877619, Int.ofNat 14911165577765471, Int.negSucc 9173990076278503, Int.ofNat 763462537489618, Int.ofNat 6684644471578831, Int.negSucc 10079116952082723, Int.ofNat 8288569520501552,
    Int.negSucc 3042263355575038, Int.negSucc 2746805038241293, Int.ofNat 5947265642601863, Int.negSucc 5301470021040119, Int.ofNat 2016578360949801, Int.ofNat 1765826509770376, Int.negSucc 3590225924618560, Int.ofNat 2820771659771076,
    Int.negSucc 617233380580828, Int.negSucc 1542720823402558, Int.ofNat 2129866084300478, Int.negSucc 1139649819167068, Int.negSucc 275690147689116, Int.ofNat 1234377093207460, Int.negSucc 1123985149700433, Int.ofNat 146042288768952,
    Int.ofNat 717319611321106, Int.negSucc 814574094885822, Int.ofNat 242021080857888, Int.ofNat 436842948192392, Int.negSucc 649255261361068, Int.ofNat 113828695318402, Int.ofNat 489086431365266, Int.negSucc 268733235222450,
    Int.negSucc 256818682476035, Int.ofNat 18914939134385, Int.ofNat 78882623862635, Int.ofNat 225210907586468, Int.ofNat 126471413948139, Int.negSucc 84904945282562, Int.negSucc 88974737626938, Int.negSucc 37036368684225,
    Int.negSucc 16118220469100, Int.negSucc 1846015839809, Int.ofNat 734902366179, Int.negSucc 127746810914, Int.ofNat 14659526001, Int.negSucc 1277734224, Int.ofNat 89707312, Int.negSucc 5202840,
    Int.ofNat 248755, Int.negSucc 11261, Int.ofNat 3356, Int.negSucc 2690, Int.ofNat 1655, Int.negSucc 818, Int.ofNat 336, Int.negSucc 121
],
  [
    Int.negSucc 11979067516216764, Int.ofNat 24101265923475545, Int.negSucc 24568077984341313, Int.ofNat 25223903370216785, Int.negSucc 26018966020917616, Int.ofNat 26702459884542094, Int.negSucc 27143714947063956, Int.ofNat 26970090633487437,
    Int.negSucc 26008071727594989, Int.ofNat 23829209540643015, Int.negSucc 20350555991031951, Int.ofNat 15294347304075614, Int.negSucc 8924213096679061, Int.ofNat 1433163485015762, Int.ofNat 6331739630032304, Int.negSucc 13533689479674457,
    Int.ofNat 18909607153757676, Int.negSucc 21400712627260645, Int.ofNat 20245238940800565, Int.negSucc 15275246158617821, Int.ofNat 7431242010185700, Int.ofNat 1780345540187912, Int.negSucc 9854754651540502, Int.ofNat 14777240473617812,
    Int.negSucc 14954260181049022, Int.ofNat 10511112465694784, Int.negSucc 3126472921560955, Int.negSucc 4556417746974235, Int.ofNat 9424392181781725, Int.negSucc 10030449199466322, Int.ofNat 6323725721369870, Int.negSucc 495001984303204,
    Int.negSucc 4516867977424788, Int.ofNat 6610328116150365, Int.negSucc 4939239653690872, Int.ofNat 1152141410903372, Int.ofNat 2498316525470936, Int.negSucc 4092768523196018, Int.ofNat 2920435342470440, Int.negSucc 373714169617512,
    Int.negSucc 1856220347409095, Int.ofNat 2493998051151913, Int.negSucc 1305779410376976, Int.negSucc 459269432148450, Int.ofNat 1473421414939427, Int.negSucc 1281963075975127, Int.ofNat 166510554256852, Int.ofNat 899419569698099,
    Int.negSucc 919511104877065, Int.ofNat 134358080680397, Int.ofNat 453038924729053, Int.negSucc 507923773650781, Int.ofNat 118339278271879, Int.ofNat 276362983867121, Int.negSucc 185148447504636, Int.negSucc 30882323163753,
    Int.negSucc 119613186770397, Int.negSucc 106737508677737, Int.ofNat 294606652857566, Int.ofNat 223206479761902, Int.negSucc 69698173288933, Int.negSucc 96726262764194, Int.negSucc 52907053010617, Int.negSucc 27227868886660,
    Int.negSucc 2785207805443, Int.ofNat 1194088539484, Int.negSucc 213139602343, Int.ofNat 24942846138, Int.negSucc 2212295573, Int.ofNat 157910624, Int.negSucc 9320872, Int.ofNat 460711,
    Int.negSucc 22107, Int.ofNat 4192, Int.negSucc 2643, Int.ofNat 1492, Int.negSucc 692, Int.ofNat 265, Int.negSucc 87, Int.ofNat 22
],
  [
    Int.ofNat 8259521061384000, Int.negSucc 16337157270947159, Int.ofNat 15683637064565862, Int.negSucc 14615434951501406, Int.ofNat 12999245353730377, Int.negSucc 10850771122625571, Int.ofNat 8074359173845349, Int.negSucc 4689662738637260,
    Int.ofNat 742075250840989, Int.ofNat 3666401039868837, Int.negSucc 8224221260963825, Int.ofNat 12674990913407063, Int.negSucc 16382789911884264, Int.ofNat 18986514197400778, Int.negSucc 19700912220358710, Int.ofNat 18367614807698493,
    Int.negSucc 14560692579126105, Int.ofNat 8820947901031427, Int.negSucc 1659366310104158, Int.negSucc 5521516486331880, Int.ofNat 11365504838615295, Int.negSucc 14484707516047202, Int.ofNat 13935135553644756, Int.negSucc 9975208424534064,
    Int.ofNat 3453712717637583, Int.ofNat 3358284235549534, Int.negSucc 8514220231523628, Int.ofNat 10164400639896763, Int.negSucc 7959221176088025, Int.ofNat 3104150170466604, Int.ofNat 2413479792385596, Int.negSucc 5971032215993261,
    Int.ofNat 6404263330021472, Int.negSucc 3804923029502714, Int.negSucc 221879675948132, Int.ofNat 3306472082795152, Int.negSucc 4157496209248734, Int.ofNat 2570831080571686, Int.ofNat 180636038925011, Int.negSucc 2172436868624035,
    Int.ofNat 2477539264480526, Int.negSucc 1198059554363782, Int.negSucc 649966346004763, Int.ofNat 1551853688686292, Int.negSucc 1161487756922729, Int.ofNat 145961354545147, Int.ofNat 808184226599457, Int.negSucc 871074769599315,
    Int.ofNat 134191561724163, Int.ofNat 316246330169975, Int.negSucc 313024500168899, Int.ofNat 212407034525741, Int.negSucc 53774278087571, Int.negSucc 138554189833173, Int.ofNat 286419758349939, Int.negSucc 229834244168147,
    Int.negSucc 322760881843443, Int.ofNat 331495036201227, Int.ofNat 307607171975402, Int.negSucc 34874653449659, Int.negSucc 87502995916579, Int.negSucc 72635864685810, Int.negSucc 43808104871335, Int.negSucc 4050930629104,
    Int.ofNat 1867611695319, Int.negSucc 342029984723, Int.ofNat 40808061688, Int.negSucc 3682851134, Int.ofNat 267251337, Int.negSucc 16078820, Int.ofNat 848983, Int.negSucc 57291,
    Int.ofNat 5889, Int.ofNat 4047, Int.negSucc 5432, Int.ofNat 3852, Int.negSucc 2065, Int.ofNat 909, Int.negSucc 345, Int.ofNat 111
],
  [
    Int.ofNat 4835046441774643, Int.negSucc 9783081502779382, Int.ofNat 10405965439515694, Int.negSucc 11213295882519846, Int.ofNat 12443539781517878, Int.negSucc 13718552855670096, Int.ofNat 15209406299790568, Int.negSucc 16470618470040460,
    Int.ofNat 17578347877832582, Int.negSucc 18037029424995329, Int.ofNat 17837074269648591, Int.negSucc 16539720299603591, Int.ofNat 14148013761616341, Int.negSucc 10507093845176829, Int.ofNat 5817175033957130, Int.negSucc 466693581700840,
    Int.negSucc 5021730312595137, Int.ofNat 9698842762105752, Int.negSucc 12934883171191362, Int.ofNat 13759359739544196, Int.negSucc 12104495735113316, Int.ofNat 7929311470153345, Int.negSucc 2291557045636568, Int.negSucc 3549260585820647,
    Int.ofNat 8020658846498748, Int.negSucc 9755277045469098, Int.ofNat 8456111493532492, Int.negSucc 4460132034704240, Int.negSucc 521567060999180, Int.ofNat 4698914898758011, Int.negSucc 6521288101940913, Int.ofNat 5355455405265732,
    Int.negSucc 2181693163627156, Int.negSucc 1498639735574810, Int.ofNat 3837530930650997, Int.negSucc 3818843111237217, Int.ofNat 1973194144141279, Int.ofNat 613509669931972, Int.negSucc 2323840432113796, Int.ofNat 2266988618219568,
    Int.negSucc 1036361790681947, Int.negSucc 604153885915762, Int.ofNat 1488244020974726, Int.negSucc 1081437940949344, Int.ofNat 233987238220607, Int.ofNat 534017625102985, Int.negSucc 824215100627918, Int.ofNat 374696643136679,
    Int.ofNat 93642428521921, Int.negSucc 271425813596174, Int.ofNat 405369881655488, Int.negSucc 325528201090808, Int.negSucc 166421715810393, Int.ofNat 576209636816750, Int.negSucc 281310462769895, Int.negSucc 499763746845967,
    Int.ofNat 323142480776665, Int.ofNat 347741776221528, Int.ofNat 21361798882064, Int.negSucc 51815407776267, Int.negSucc 95846155613317, Int.negSucc 67242746496182, Int.negSucc 5686700204792, Int.ofNat 2812895934463,
    Int.negSucc 528097446883, Int.ofNat 64223111564, Int.negSucc 5897441463, Int.ofNat 435127486, Int.negSucc 26601965, Int.ofNat 1397617, Int.negSucc 67948, Int.negSucc 4749,
    Int.ofNat 8582, Int.negSucc 5013, Int.ofNat 1747, Int.negSucc 191, Int.negSucc 226, Int.ofNat 202, Int.negSucc 110, Int.ofNat 43
],
  [
    Int.negSucc 7878488656334115, Int.ofNat 15674333831226296, Int.negSucc 15512534101087779, Int.ofNat 15136049049752620, Int.negSucc 14601295360412843, Int.ofNat 13717146890156192, Int.negSucc 12543340975828775, Int.ofNat 10849353581214112,
    Int.negSucc 8751459279406338, Int.ofNat 6033902310227760, Int.negSucc 2945588204943497, Int.negSucc 620194721950530, Int.ofNat 4214209931429042, Int.negSucc 7747094409950675, Int.ofNat 10600675228104560, Int.negSucc 12519605867438834,
    Int.ofNat 12962285116982477, Int.negSucc 11753337869891496, Int.ofNat 8875021548068656, Int.negSucc 4594329450786684, Int.negSucc 275202102893062, Int.ofNat 4966259296921613, Int.negSucc 8241474883239652, Int.ofNat 9474138164002577,
    Int.negSucc 8194298512386878, Int.ofNat 4809503285158745, Int.negSucc 409111822793388, Int.negSucc 3750355867405968, Int.ofNat 6092567880925795, Int.negSucc 6112349323226929, Int.ofNat 3845061701893071, Int.negSucc 380401356735231,
    Int.negSucc 2606673480745187, Int.ofNat 4130388860431941, Int.negSucc 3447438662198190, Int.ofNat 1325238647434056, Int.ofNat 962228438080431, Int.negSucc 2458457172717727, Int.ofNat 2233967326741248, Int.negSucc 945309470976525,
    Int.negSucc 512083459507689, Int.ofNat 1493293232176300, Int.negSucc 1264074908691033, Int.ofNat 399636349479231, Int.ofNat 390128296940845, Int.negSucc 915255281723608, Int.ofNat 739986634564899, Int.negSucc 71191741582075,
    Int.negSucc 460437274249321, Int.ofNat 628614266165503, Int.negSucc 396749078704466, Int.negSucc 257318753796439, Int.ofNat 718620502576163, Int.negSucc 269603720395682, Int.negSucc 565300979811215, Int.ofNat 268984818851838,
    Int.ofNat 312241477711715, Int.ofNat 96775896740868, Int.ofNat 18695953250923, Int.negSucc 121563425906747, Int.negSucc 98591511896268, Int.negSucc 7714988788672, Int.ofNat 4081265206139, Int.negSucc 784805736662,
    Int.ofNat 97259824586, Int.negSucc 9086942175, Int.ofNat 681706625, Int.negSucc 42409706, Int.ofNat 2266336, Int.negSucc 79689, Int.negSucc 41225, Int.ofNat 30656,
    Int.negSucc 9243, Int.negSucc 3002, Int.ofNat 5885, Int.negSucc 4486, Int.ofNat 2453, Int.negSucc 1085, Int.ofNat 403, Int.negSucc 132
],
  [
    Int.ofNat 79694349481821, Int.negSucc 26525064658512, Int.negSucc 437371199980521, Int.ofNat 1163359146441024, Int.negSucc 2193052775634047, Int.ofNat 3460136117919269, Int.negSucc 4946824780971559, Int.ofNat 6582609083333206,
    Int.negSucc 8243149876272891, Int.ofNat 9845670736175968, Int.negSucc 11127495214448986, Int.ofNat 12013893620933902, Int.negSucc 12136099810894560, Int.ofNat 11508213817499896, Int.negSucc 9795763978490508, Int.ofNat 7238718679650314,
    Int.negSucc 3765174626071602, Int.negSucc 66348663884672, Int.ofNat 3907303546369893, Int.negSucc 7039918067123996, Int.ofNat 8863832529780387, Int.negSucc 9034728496830720, Int.ofNat 7252867540478194, Int.negSucc 4113681536229723,
    Int.ofNat 68876756364810, Int.ofNat 3561672731071124, Int.negSucc 5953930427654105, Int.ofNat 6371910949752101, Int.negSucc 4663486505459801, Int.ofNat 1747116038213469, Int.ofNat 1580098565021713, Int.negSucc 3750568987976579,
    Int.ofNat 4204836868050651, Int.negSucc 2933830929709900, Int.ofNat 480095315513471, Int.ofNat 1611393273112942, Int.negSucc 2723604841161862, Int.ofNat 2321635110139743, Int.negSucc 755319470478926, Int.negSucc 752434931200958,
    Int.ofNat 1692781317642752, Int.negSucc 1539087610666672, Int.ofNat 449945725924560, Int.ofNat 583479719714472, Int.negSucc 1125551805053420, Int.ofNat 958116412372299, Int.negSucc 72192252184538, Int.negSucc 758223609412044,
    Int.ofNat 780266837197212, Int.negSucc 256965102640306, Int.negSucc 356077172667829, Int.ofNat 659315317334102, Int.negSucc 220656708123852, Int.negSucc 475964572003890, Int.ofNat 183391777907444, Int.ofNat 181738661370630,
    Int.ofNat 184460687471109, Int.ofNat 128477241002533, Int.negSucc 148200367653864, Int.negSucc 138220994009490, Int.negSucc 10128827232229, Int.ofNat 5706246986623, Int.negSucc 1122901794075, Int.ofNat 141779202951,
    Int.negSucc 13477235898, Int.ofNat 1027922686, Int.negSucc 64903502, Int.ofNat 3480266, Int.negSucc 129317, Int.negSucc 38099, Int.ofNat 24157, Int.negSucc 2888,
    Int.negSucc 5993, Int.ofNat 5787, Int.negSucc 3047, Int.ofNat 1019, Int.negSucc 149, Int.negSucc 74, Int.ofNat 69, Int.negSucc 37
],
  [
    Int.ofNat 5518703751820071, Int.negSucc 10991914583733697, Int.ofNat 11127094149353886, Int.negSucc 11141397565486085, Int.ofNat 11269727903222582, Int.negSucc 11189609452568798, Int.ofNat 11091353625323949, Int.negSucc 10652560483551221,
    Int.ofNat 10014946953385168, Int.negSucc 8905374329911857, Int.ofNat 7427888640233627, Int.negSucc 5447895528730804, Int.ofNat 3062350988198019, Int.negSucc 387584080649127, Int.negSucc 2458239033796889, Int.ofNat 5044697638626067,
    Int.negSucc 7264668398545873, Int.ofNat 8479884127939297, Int.negSucc 8742359841567897, Int.ofNat 7552095873929911, Int.negSucc 5321075901759415, Int.ofNat 2114216576526767, Int.ofNat 1314051471356141, Int.negSucc 4263955562415774,
    Int.ofNat 6149157246451861, Int.negSucc 6240153085721430, Int.ofNat 4848184844301731, Int.negSucc 2042260118713566, Int.negSucc 998694831892910, Int.ofNat 3434283072613707, Int.negSucc 4498511991591944, Int.ofNat 3691752645177262,
    Int.negSucc 1763523679275540, Int.negSucc 731671128466697, Int.ofNat 2529369842226732, Int.negSucc 2913806087508177, Int.ofNat 2053856032700591, Int.negSucc 237002255868626, Int.negSucc 1354283988546542, Int.ofNat 1943716911985374,
    Int.negSucc 1528136479617728, Int.ofNat 241513635112865, Int.ofNat 986126048841539, Int.negSucc 1301513379475674, Int.ofNat 857158513223050, Int.ofNat 75036272272748, Int.negSucc 943706888480679, Int.ofNat 799481812202918,
    Int.negSucc 38562507081079, Int.negSucc 399111252792539, Int.ofNat 447740015508615, Int.negSucc 179599847980453, Int.negSucc 243514065263326, Int.ofNat 93031243675784, Int.negSucc 40451469250343, Int.ofNat 273413836175615,
    Int.ofNat 275338613166033, Int.negSucc 173674378578437, Int.negSucc 185436638680542, Int.negSucc 12885874798019, Int.ofNat 7690344611316, Int.negSucc 1547290369405, Int.ofNat 198998953363, Int.negSucc 19245885405,
    Int.ofNat 1492641713, Int.negSucc 95800630, Int.ofNat 5163557, Int.negSucc 138912, Int.negSucc 72455, Int.ofNat 14053, Int.ofNat 25730, Int.negSucc 26701,
    Int.ofNat 11942, Int.negSucc 241, Int.negSucc 4018, Int.ofNat 3745, Int.negSucc 2252, Int.ofNat 1053, Int.negSucc 412, Int.ofNat 136
],
  [
    Int.negSucc 2429952552909800, Int.ofNat 4712655788109357, Int.negSucc 4502048004826466, Int.ofNat 3983797105591873, Int.negSucc 3398145765186061, Int.ofNat 2474829747787141, Int.negSucc 1492567552360551, Int.ofNat 158847090024228,
    Int.ofNat 1175529451783779, Int.negSucc 2801516187752138, Int.ofNat 4274035465213607, Int.negSucc 5846705536709197, Int.ofNat 7000536128628711, Int.negSucc 7925082947992189, Int.ofNat 8128254807476621, Int.negSucc 7747023065009204,
    Int.ofNat 6511864785801381, Int.negSucc 4566148602302938, Int.ofNat 2080821800354980, Int.ofNat 747326331687039, Int.negSucc 3268074270438256, Int.ofNat 5317667049013134, Int.negSucc 6121225278077916, Int.ofNat 5796962775277020,
    Int.negSucc 4099975920224266, Int.ofNat 1577314418732694, Int.ofNat 1138371677880254, Int.negSucc 3430527044244950, Int.ofNat 4378343342819012, Int.negSucc 4020813471165235, Int.ofNat 2274599514601196, Int.ofNat 52252498008908,
    Int.negSucc 2025836118074399, Int.ofNat 3093180092077119, Int.negSucc 2643173705758112, Int.ofNat 1186985422865173, Int.ofNat 554227405614867, Int.negSucc 1899463298083769, Int.ofNat 1979142878241199, Int.negSucc 1091269602177581,
    Int.negSucc 160734257777947, Int.ofNat 1268208829875853, Int.negSucc 1308080331781031, Int.ofNat 531880153553138, Int.ofNat 255710104774280, Int.negSucc 887536704676331, Int.ofNat 711952611448720, Int.ofNat 75661856031325,
    Int.negSucc 358221528592913, Int.ofNat 218628078289441, Int.negSucc 188142023316965, Int.ofNat 59855923380070, Int.ofNat 28950648842749, Int.negSucc 323177993875314, Int.ofNat 350431375741768, Int.ofNat 448754987338247,
    Int.negSucc 195664400277596, Int.negSucc 238219432627186, Int.negSucc 15906001410126, Int.ofNat 9992866765901, Int.negSucc 2053799577355, Int.ofNat 269004935406, Int.negSucc 26469339377, Int.ofNat 2087316805,
    Int.negSucc 136142240, Int.ofNat 7524773, Int.negSucc 264514, Int.negSucc 94940, Int.ofNat 36726, Int.ofNat 21239, Int.negSucc 31138, Int.ofNat 15934,
    Int.negSucc 1531, Int.negSucc 4145, Int.ofNat 4049, Int.negSucc 2357, Int.ofNat 1024, Int.negSucc 355, Int.ofNat 97, Int.negSucc 22
]
]

private def st_LHA_cc0_p6 : List (List Int) := [
  [
    Int.negSucc 2716351839321173, Int.ofNat 5437313285662826, Int.negSucc 5641513139452709, Int.ofNat 5844048315769686, Int.negSucc 6201973732303061, Int.ofNat 6522834907030612, Int.negSucc 6903282764570792, Int.ofNat 7181278079564580,
    Int.negSucc 7365243118680341, Int.ofNat 7355158993129742, Int.negSucc 7056156651476521, Int.ofNat 6479345577728266, Int.negSucc 5443502548189615, Int.ofNat 4132091082416801, Int.negSucc 2338283749372585, Int.ofNat 456893604687566,
    Int.ofNat 1656900586172775, Int.negSucc 3450644882805825, Int.ofNat 4953582235440839, Int.negSucc 5672758209612783, Int.ofNat 5575251482259759, Int.negSucc 4569337040178810, Int.ofNat 2706844266106397, Int.negSucc 503263265240449,
    Int.negSucc 1833339153667580, Int.ofNat 3477304947489629, Int.negSucc 4246404735649462, Int.ofNat 3795790258828952, Int.negSucc 2263049543337740, Int.ofNat 290136588697687, Int.ofNat 1720101973616340, Int.negSucc 2814921602619610,
    Int.ofNat 2822339907574928, Int.negSucc 1809921224911692, Int.ofNat 71489548048833, Int.ofNat 1292718310294339, Int.negSucc 2003681898330820, Int.ofNat 1694235497839276, Int.negSucc 485574828092187, Int.negSucc 556670742334303,
    Int.ofNat 1248595220788688, Int.negSucc 1153686548869431, Int.ofNat 248945106498028, Int.ofNat 364183466690214, Int.negSucc 668782082914070, Int.ofNat 608471855299331, Int.negSucc 12702644963394, Int.negSucc 263319196392019,
    Int.ofNat 120818331417072, Int.negSucc 261788792342701, Int.ofNat 323875316202428, Int.ofNat 15959465518985, Int.negSucc 611411151226797, Int.ofNat 402949512270149, Int.ofNat 630087578839344, Int.negSucc 211972979703054,
    Int.negSucc 293177167653586, Int.negSucc 19072738606582, Int.ofNat 12522130487889, Int.negSucc 2626593282563, Int.ofNat 350298161655, Int.negSucc 35069171957, Int.ofNat 2812271747, Int.negSucc 186348920,
    Int.ofNat 10423030, Int.negSucc 397725, Int.negSucc 78720, Int.ofNat 9984, Int.ofNat 37576, Int.negSucc 25766, Int.negSucc 395, Int.ofNat 11440,
    Int.negSucc 8597, Int.ofNat 2529, Int.ofNat 983, Int.negSucc 1734, Int.ofNat 1260, Int.negSucc 661, Int.ofNat 276, Int.negSucc 99
],
  [
    Int.ofNat 2832647137604127, Int.negSucc 5559766514775746, Int.ofNat 5525237782280866, Int.negSucc 5267503376414607, Int.ofNat 5058439316991886, Int.negSucc 4594371126109511, Int.ofNat 4139799730413528, Int.negSucc 3397317117747588,
    Int.ofNat 2626282979928262, Int.negSucc 1571329498548463, Int.ofNat 483663145204042, Int.ofNat 795568542721245, Int.negSucc 2040490390553766, Int.ofNat 3256268177747367, Int.negSucc 4285282685874099, Int.ofNat 4956880685280749,
    Int.negSucc 5257329240960611, Int.ofNat 4903119255367597, Int.negSucc 4109398674831933, Int.ofNat 2643682477437506, Int.negSucc 959311890275718, Int.negSucc 941526889479021, Int.ofNat 2553791891274135, Int.negSucc 3610439770787214,
    Int.ofNat 3941372895142190, Int.negSucc 3248457667607094, Int.ofNat 1983937244430000, Int.negSucc 150510484827694, Int.negSucc 1469254815040675, Int.ofNat 2529570381024449, Int.negSucc 2783802136618959, Int.ofNat 1928836675274189,
    Int.negSucc 703275775520524, Int.negSucc 779273176620627, Int.ofNat 1716432900206587, Int.negSucc 1730881216829328, Int.ofNat 1218524459308679, Int.negSucc 46718997592842, Int.negSucc 819331186384353, Int.ofNat 1069834439113307,
    Int.negSucc 958569903994318, Int.ofNat 180176879192925, Int.ofNat 397228105319414, Int.negSucc 510158195002264, Int.ofNat 571396859811594, Int.negSucc 238927568543854, Int.negSucc 187163831049926, Int.ofNat 231808780336873,
    Int.negSucc 379278344739938, Int.ofNat 443299773874078, Int.ofNat 63458245633934, Int.negSucc 839649852420751, Int.ofNat 422053895831646, Int.ofNat 795165542263651, Int.negSucc 220919607353287, Int.negSucc 345789537460286,
    Int.negSucc 22238313685765, Int.ofNat 15135283563181, Int.negSucc 3237101484444, Int.ofNat 439509675686, Int.negSucc 44767882528, Int.ofNat 3651049216, Int.negSucc 246111078, Int.ofNat 14166854,
    Int.negSucc 567085, Int.negSucc 172167, Int.ofNat 49528, Int.ofNat 63495, Int.negSucc 56568, Int.ofNat 5922, Int.ofNat 20958, Int.negSucc 18381,
    Int.ofNat 6517, Int.ofNat 1300, Int.negSucc 3400, Int.ofNat 2650, Int.negSucc 1439, Int.ofNat 617, Int.negSucc 225, Int.ofNat 68
],
  [
    Int.ofNat 483547506139733, Int.negSucc 1058908400518240, Int.ofNat 1164912832929050, Int.negSucc 1454937980004029, Int.ofNat 1738695887821080, Int.negSucc 2203415166867750, Int.ofNat 2615103891502388, Int.negSucc 3188074269017983,
    Int.ofNat 3625681696605578, Int.negSucc 4170248175082801, Int.ofNat 4460635182986867, Int.negSucc 4760085324803818, Int.ofNat 4677172187716755, Int.negSucc 4481185206809320, Int.ofNat 3835870121174601, Int.negSucc 2991521467220538,
    Int.ofNat 1796190760336560, Int.negSucc 438254784710740, Int.negSucc 934319461268593, Int.ofNat 2266300496702446, Int.negSucc 3118049199541597, Int.ofNat 3653481041444526, Int.negSucc 3366465466493146, Int.ofNat 2659192390217023,
    Int.negSucc 1334814240982016, Int.negSucc 146895192781067, Int.ofNat 1448101685096688, Int.negSucc 2439047601819182, Int.ofNat 2499917965264632, Int.negSucc 2082944600489730, Int.ofNat 917999909292768, Int.ofNat 336857641292323,
    Int.negSucc 1262734859975306, Int.ofNat 1820428353404600, Int.negSucc 1405917063177462, Int.ofNat 715798126687610, Int.ofNat 197470714878543, Int.negSucc 989352394481662, Int.ofNat 1003192579459033, Int.negSucc 809555206792464,
    Int.ofNat 232348915030052, Int.ofNat 444809655744650, Int.negSucc 582403943979543, Int.ofNat 607405219601825, Int.negSucc 414773164036376, Int.negSucc 199791272456571, Int.ofNat 508816472748660, Int.negSucc 490743105380801,
    Int.ofNat 362979474836246, Int.ofNat 161579764106554, Int.negSucc 951049219192385, Int.ofNat 404717175520557, Int.ofNat 918913243139560, Int.negSucc 221668105948941, Int.negSucc 390959012760656, Int.negSucc 25231789099764,
    Int.ofNat 17647910763872, Int.negSucc 3845177267934, Int.ofNat 531405033271, Int.negSucc 55074646399, Int.ofNat 4568311228, Int.negSucc 313149875, Int.ofNat 18570419, Int.negSucc 890273,
    Int.negSucc 250772, Int.ofNat 142724, Int.ofNat 39508, Int.negSucc 70819, Int.ofNat 21923, Int.ofNat 12536, Int.negSucc 14561, Int.ofNat 4865,
    Int.ofNat 1399, Int.negSucc 2462, Int.ofNat 1424, Int.negSucc 452, Int.ofNat 18, Int.ofNat 70, Int.negSucc 55, Int.ofNat 23
],
  [
    Int.negSucc 2189396563272917, Int.ofNat 4323910189330394, Int.negSucc 4380716720108149, Int.ofNat 4323969220901984, Int.negSucc 4347921316429021, Int.ofNat 4248275639759226, Int.negSucc 4166941438558744, Int.ofNat 3952029183004318,
    Int.negSucc 3666689904177482, Int.ofNat 3253502804432466, Int.negSucc 2673146204297432, Int.ofNat 2012552124931680, Int.negSucc 1116974834027774, Int.ofNat 259896568318001, Int.ofNat 820537148757068, Int.negSucc 1663970943255422,
    Int.ofNat 2602586746511000, Int.negSucc 3078221692122560, Int.ofNat 3429187439513870, Int.negSucc 3204212307122546, Int.ofNat 2663914237896698, Int.negSucc 1725466901688111, Int.ofNat 480068389181853, Int.ofNat 652293405710169,
    Int.negSucc 1820326342335390, Int.ofNat 2314880239603578, Int.negSucc 2498759783982341, Int.ofNat 1931600952914229, Int.negSucc 977695698191667, Int.negSucc 75910718322896, Int.ofNat 1193465468967172, Int.negSucc 1608249715224825,
    Int.ofNat 1693243698093433, Int.negSucc 1107649974278000, Int.ofNat 180215914465764, Int.ofNat 518724488891849, Int.negSucc 1168364137341987, Int.ofNat 1111013736209480, Int.negSucc 653433164627754, Int.ofNat 131199886394590,
    Int.ofNat 602318440917954, Int.negSucc 853628261194412, Int.ofNat 639166405174884, Int.negSucc 353884134144278, Int.negSucc 328818645250960, Int.ofNat 812804502731963, Int.negSucc 541854941264375, Int.ofNat 101671597674535,
    Int.ofNat 284225535665115, Int.negSucc 915553134985186, Int.ofNat 354522579465575, Int.ofNat 980921922746954, Int.negSucc 214396605818526, Int.negSucc 423791160071537, Int.negSucc 27869991542297, Int.ofNat 19853582461507,
    Int.negSucc 4402802021519, Int.ofNat 619256106831, Int.negSucc 65304928339, Int.ofNat 5510361155, Int.negSucc 384324147, Int.ofNat 23358106, Int.negSucc 1122713, Int.negSucc 401787,
    Int.ofNat 203056, Int.ofNat 78748, Int.negSucc 106132, Int.ofNat 18707, Int.ofNat 27653, Int.negSucc 18748, Int.negSucc 1107, Int.ofNat 8234,
    Int.negSucc 5362, Int.ofNat 983, Int.ofNat 1154, Int.negSucc 1376, Int.ofNat 894, Int.negSucc 440, Int.ofNat 174, Int.negSucc 60
],
  [
    Int.ofNat 809326759910005, Int.negSucc 1478000786534533, Int.ofNat 1491094920100424, Int.negSucc 1218117015552358, Int.ofNat 1101572721383831, Int.negSucc 688574120973336, Int.ofNat 439116429427890, Int.ofNat 109436442189791,
    Int.negSucc 478322069118947, Int.ofNat 1118219057886673, Int.negSucc 1549202884599867, Int.ofNat 2166933818094691, Int.negSucc 2538227039526739, Int.ofNat 2943084674662419, Int.negSucc 3078959840452137, Int.ofNat 3048299673606909,
    Int.negSucc 2787007719248416, Int.ofNat 2187692208800969, Int.negSucc 1508970984384602, Int.ofNat 464851187987285, Int.ofNat 390482278834014, Int.negSucc 1413551726024057, Int.ofNat 1976144715262027, Int.negSucc 2349592388353440,
    Int.ofNat 2213596728963078, Int.negSucc 1624504567907592, Int.ofNat 860448827087085, Int.ofNat 250672943823936, Int.negSucc 997409427429158, Int.ofNat 1627029875499533, Int.negSucc 1670232390557026, Int.ofNat 1207013861232822,
    Int.negSucc 572329483357703, Int.negSucc 397471023671097, Int.ofNat 948809855993604, Int.negSucc 1203170389908948, Int.ofNat 1064084981438295, Int.negSucc 341702049964851, Int.negSucc 243127898500182, Int.ofNat 770092323968175,
    Int.negSucc 1018200190922607, Int.ofNat 516284308972283, Int.negSucc 11665404566660, Int.negSucc 492976460329195, Int.ofNat 941935222739692, Int.negSucc 468717463110814, Int.negSucc 258855314159598, Int.ofNat 386020181859617,
    Int.negSucc 741293721679514, Int.ofNat 280631054089027, Int.ofNat 970376091213361, Int.negSucc 200256175447976, Int.negSucc 440446797056390, Int.negSucc 29971221933748, Int.ofNat 21550938281660, Int.negSucc 4860036407742,
    Int.ofNat 695589202311, Int.negSucc 74645274731, Int.ofNat 6407628999, Int.negSucc 454778674, Int.ofNat 28560866, Int.negSucc 1496117, Int.negSucc 653422, Int.ofNat 369495,
    Int.ofNat 119544, Int.negSucc 195158, Int.ofNat 46336, Int.ofNat 48295, Int.negSucc 41353, Int.ofNat 5224, Int.ofNat 12103, Int.negSucc 10194,
    Int.ofNat 3257, Int.ofNat 895, Int.negSucc 1816, Int.ofNat 1315, Int.negSucc 675, Int.ofNat 273, Int.negSucc 95, Int.ofNat 26
],
  [
    Int.ofNat 1350025612054086, Int.negSucc 2694824093017068, Int.ofNat 2788984973086945, Int.negSucc 2875776062250458, Int.ofNat 3030150391372729, Int.negSucc 3185563781342976, Int.ofNat 3342204064461699, Int.negSucc 3511367714431702,
    Int.ofNat 3579182053830233, Int.negSucc 3672342042871991, Int.ofNat 3533678402609697, Int.negSucc 3437082715087677, Int.ofNat 2980255410164042, Int.negSucc 2595564269301035, Int.ofNat 1782502118125499, Int.negSucc 1097884463118664,
    Int.ofNat 51798171553033, Int.ofNat 781343395620703, Int.negSucc 1726981746136173, Int.ofNat 2379539902551007, Int.negSucc 2766338161065055, Int.ofNat 2861661628977896, Int.negSucc 2382915362100284, Int.ofNat 1775001865401955,
    Int.negSucc 626725052186785, Int.negSucc 352595488118748, Int.ofNat 1389528252956002, Int.negSucc 2024754378550098, Int.ofNat 2091999567771192, Int.negSucc 1840548622439619, Int.ofNat 876191401820862, Int.ofNat 25263748789574,
    Int.negSucc 987820149717090, Int.ofNat 1603289584347316, Int.negSucc 1456875731239239, Int.ofNat 1099704553502729, Int.negSucc 130524082878629, Int.negSucc 737583500344462, Int.ofNat 1073375307946932, Int.negSucc 1234908979383362,
    Int.ofNat 514938360226889, Int.ofNat 313562486162860, Int.negSucc 661227372599307, Int.ofNat 1008316761784723, Int.negSucc 435774794433201, Int.negSucc 484397754183814, Int.ofNat 438304015216241, Int.negSucc 538254352379968,
    Int.ofNat 186406673036567, Int.ofNat 888802477841569, Int.negSucc 181123382368313, Int.negSucc 438865233197529, Int.negSucc 31371718813591, Int.ofNat 22573595712974, Int.negSucc 5172266578437, Int.ofNat 753202703187,
    Int.negSucc 82255747094, Int.ofNat 7184138040, Int.negSucc 518818256, Int.ofNat 33708047, Int.negSucc 2065279, Int.negSucc 870104, Int.ofNat 613568, Int.ofNat 90450,
    Int.negSucc 268338, Int.ofNat 92990, Int.ofNat 45528, Int.negSucc 51744, Int.ofNat 11315, Int.ofNat 10251, Int.negSucc 9254, Int.ofNat 2427,
    Int.ofNat 1212, Int.negSucc 1568, Int.ofNat 831, Int.negSucc 250, Int.ofNat 9, Int.ofNat 35, Int.negSucc 28, Int.ofNat 10
],
  [
    Int.negSucc 681587076281710, Int.ofNat 1236538877854386, Int.negSucc 1266802827499389, Int.ofNat 1038666385503107, Int.negSucc 970548549959424, Int.ofNat 632011045415941, Int.negSucc 460190384182828, Int.ofNat 10087083652786,
    Int.ofNat 261620906369495, Int.negSucc 796096753185095, Int.ofNat 1134705465217162, Int.negSucc 1673653974544023, Int.ofNat 1997551413746668, Int.negSucc 2395427149720603, Int.ofNat 2571938923911245, Int.negSucc 2640571993818550,
    Int.ofNat 2522933123673478, Int.negSucc 2115131070438296, Int.ofNat 1632216025571632, Int.negSucc 779888412124564, Int.ofNat 49519523339565, Int.ofNat 923219053234869, Int.negSucc 1554163078696878, Int.ofNat 2095274631355971,
    Int.negSucc 2204708647513471, Int.ofNat 1882589099982961, Int.negSucc 1319932189413637, Int.ofNat 298024737269598, Int.ofNat 541172275492296, Int.negSucc 1401775709321489, Int.ofNat 1775593942196548, Int.negSucc 1606185201980185,
    Int.ofNat 1137982695931111, Int.negSucc 110176623350266, Int.negSucc 678115878370214, Int.ofNat 1292748270188475, Int.negSucc 1450877644704360, Int.ofNat 843509176900809, Int.negSucc 178715006985075, Int.negSucc 654174948749912,
    Int.ofNat 1184035375585734, Int.negSucc 857783966811739, Int.ofNat 430738588139237, Int.ofNat 309262758935636, Int.negSucc 919112373825052, Int.ofNat 590188984640830, Int.negSucc 140952008605699, Int.negSucc 151417965918498,
    Int.ofNat 701580602209926, Int.negSucc 159212969740386, Int.negSucc 419173531105502, Int.negSucc 31944103646408, Int.ofNat 22816814166942, Int.negSucc 5307325649742, Int.ofNat 786275530927, Int.negSucc 87391130840,
    Int.ofNat 7767165064, Int.negSucc 571241226, Int.ofNat 38607250, Int.negSucc 2637742, Int.negSucc 1258758, Int.ofNat 968134, Int.ofNat 82445, Int.negSucc 399006,
    Int.ofNat 158550, Int.ofNat 54908, Int.negSucc 72968, Int.ofNat 16681, Int.ofNat 13043, Int.negSucc 10034, Int.ofNat 214, Int.ofNat 3499,
    Int.negSucc 2373, Int.ofNat 474, Int.ofNat 453, Int.negSucc 555, Int.ofNat 358, Int.negSucc 175, Int.ofNat 67, Int.negSucc 24
],
  [
    Int.negSucc 200488732330073, Int.ofNat 442378048474243, Int.negSucc 495596869972001, Int.ofNat 636427010377346, Int.negSucc 772692975321323, Int.ofNat 1009197788203086, Int.negSucc 1206061315694819, Int.ofNat 1517624497399073,
    Int.negSucc 1732481812792222, Int.ofNat 2068317017811167, Int.negSucc 2229111566350838, Int.ofNat 2498063631318198, Int.negSucc 2505372101159700, Int.ofNat 2583127771151611, Int.negSucc 2337305195020508, Int.ofNat 2106626403291358,
    Int.negSucc 1567653842352305, Int.ofNat 996996421357416, Int.negSucc 261893077099084, Int.negSucc 505443636429209, Int.ofNat 1164551172797511, Int.negSucc 1788578931363402, Int.ofNat 2011698771599937, Int.negSucc 2096386396979047,
    Int.ofNat 1682687261983232, Int.negSucc 1083040126255287, Int.ofNat 261343531540251, Int.ofNat 650216335887762, Int.negSucc 1240232069487740, Int.ofNat 1707827664198007, Int.negSucc 1524378953449381, Int.ofNat 1072481467233927,
    Int.negSucc 314269850328195, Int.negSucc 595881983660003, Int.ofNat 1055324396506388, Int.negSucc 1326569473494894, Int.ofNat 976343208500816, Int.negSucc 232934817424357, Int.negSucc 314551647293984, Int.ofNat 973322462720161,
    Int.negSucc 891939310289849, Int.ofNat 418152113051641, Int.negSucc 25083271304953, Int.negSucc 605867521167912, Int.ofNat 630649747745053, Int.negSucc 61631050854771, Int.ofNat 89302999158494, Int.ofNat 389307788197281,
    Int.negSucc 293269647666271, Int.negSucc 383671631100166, Int.negSucc 31615736016863, Int.ofNat 22255042506381, Int.negSucc 5250921137704, Int.ofNat 791331603663, Int.negSucc 89521785081, Int.ofNat 8098306614,
    Int.negSucc 607035625, Int.ofNat 42895074, Int.negSucc 3214063, Int.negSucc 1851831, Int.ofNat 1505682, Int.ofNat 77576, Int.negSucc 637231, Int.ofNat 290687,
    Int.ofNat 76453, Int.negSucc 134700, Int.ofNat 44476, Int.ofNat 17472, Int.negSucc 21488, Int.ofNat 5838, Int.ofNat 3289, Int.negSucc 3769,
    Int.ofNat 1423, Int.ofNat 180, Int.negSucc 609, Int.ofNat 466, Int.negSucc 247, Int.ofNat 101, Int.negSucc 36, Int.ofNat 8
]
]

private def st_LHA_cc0_p7 : List (List Int) := [
  [
    Int.ofNat 7885233440763, Int.ofNat 34780367558991, Int.negSucc 29422738522932, Int.ofNat 127037776077635, Int.negSucc 163727282039778, Int.ofNat 307585170883671, Int.negSucc 380157756745367, Int.ofNat 562103890077199,
    Int.negSucc 656964463079241, Int.ofNat 854411811589289, Int.negSucc 945072800482961, Int.ofNat 1114470539075663, Int.negSucc 1159084699109855, Int.ofNat 1236582533335403, Int.negSucc 1185064877336565, Int.ofNat 1103470106518497,
    Int.negSucc 920253869951585, Int.ofNat 647852727144594, Int.negSucc 348265093214650, Int.negSucc 60279160758902, Int.ofNat 380025665403058, Int.negSucc 757528330142384, Int.ofNat 935843478183559, Int.negSucc 1056689868120931,
    Int.ofNat 959067016476402, Int.negSucc 696565496085537, Int.ofNat 352701356488134, Int.ofNat 146883306125832, Int.negSucc 488947996626198, Int.ofNat 818505455322487, Int.negSucc 856096670094745, Int.ofNat 681620704865095,
    Int.negSucc 372509784065231, Int.negSucc 139630318701274, Int.ofNat 458420941001319, Int.negSucc 693655619456808, Int.ofNat 655128877488055, Int.negSucc 295653553159956, Int.negSucc 12970218779703, Int.ofNat 425770879765474,
    Int.negSucc 556497972377370, Int.ofNat 364809474727485, Int.negSucc 161522316762275, Int.negSucc 215799802349702, Int.ofNat 406184922366804, Int.negSucc 197889778470151, Int.ofNat 130096378555615, Int.ofNat 118895219285904,
    Int.negSucc 242750770759516, Int.negSucc 30383515291007, Int.ofNat 20946316424912, Int.negSucc 5009111897024, Int.ofNat 767837317833, Int.negSucc 88422835725, Int.ofNat 8143727964, Int.negSucc 622694789,
    Int.ofNat 45846642, Int.negSucc 3520743, Int.negSucc 2548634, Int.ofNat 2056154, Int.ofNat 106140, Int.negSucc 916949, Int.ofNat 441273, Int.ofNat 105147,
    Int.negSucc 210829, Int.ofNat 79826, Int.ofNat 22113, Int.negSucc 36051, Int.ofNat 14062, Int.ofNat 1756, Int.negSucc 4770, Int.ofNat 2477,
    Int.negSucc 399, Int.negSucc 335, Int.ofNat 324, Int.negSucc 166, Int.ofNat 56, Int.negSucc 16, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.negSucc 261810336380566, Int.ofNat 497941451764672, Int.negSucc 493015166459397, Int.ofNat 434800474374353, Int.negSucc 398321179683216, Int.ofNat 303608220451519, Int.negSucc 233179014774145, Int.ofNat 99423289686915,
    Int.ofNat 4606985001894, Int.negSucc 172005046463871, Int.ofNat 299801901427304, Int.negSucc 479253279861958, Int.ofNat 604610027615714, Int.negSucc 752637163906151, Int.ofNat 831025175890115, Int.negSucc 886634378874692,
    Int.ofNat 865725504179059, Int.negSucc 773638398669534, Int.ofNat 622001457967364, Int.negSucc 375858483738630, Int.ofNat 122769590518123, Int.ofNat 192537680395279, Int.negSucc 436089909290634, Int.ofNat 649874307738651,
    Int.negSucc 732037960756844, Int.ofNat 683783582383211, Int.negSucc 525895623532300, Int.ofNat 221912974776358, Int.ofNat 70097294021971, Int.negSucc 385027106700215, Int.ofNat 555744846668431, Int.negSucc 573468120141164,
    Int.ofNat 451960169274660, Int.negSucc 149431815065269, Int.negSucc 126346088100222, Int.ofNat 375986846341989, Int.negSucc 473870615966258, Int.ofNat 337505920328447, Int.negSucc 151973422937952, Int.negSucc 143498689080869,
    Int.ofNat 322759106635284, Int.negSucc 293954381393357, Int.ofNat 206190594939600, Int.ofNat 27590877135391, Int.negSucc 206974390443213, Int.ofNat 140431158035239, Int.negSucc 129586152738013, Int.negSucc 19494138837923,
    Int.ofNat 123626707987940, Int.ofNat 19022459201861, Int.negSucc 4607244445425, Int.ofNat 718294742488, Int.negSucc 84212610117, Int.ofNat 7898961019, Int.negSucc 616677072, Int.ofNat 47077704,
    Int.negSucc 3392448, Int.negSucc 3350860, Int.ofNat 2547092, Int.ofNat 222464, Int.negSucc 1244339, Int.ofNat 586578, Int.ofNat 163017, Int.negSucc 304301,
    Int.ofNat 111548, Int.ofNat 37699, Int.negSucc 55876, Int.ofNat 20489, Int.ofNat 4135, Int.negSucc 8100, Int.ofNat 3830, Int.negSucc 330,
    Int.negSucc 739, Int.ofNat 577, Int.negSucc 242, Int.ofNat 50, Int.ofNat 5, Int.negSucc 13, Int.ofNat 5, Int.negSucc 4
],
  [
    Int.ofNat 73335856679961, Int.negSucc 141102558600969, Int.ofNat 139597814146284, Int.negSucc 126469086566870, Int.ofNat 117499505828196, Int.negSucc 95652630629891, Int.ofNat 78325413864182, Int.negSucc 46779617377653,
    Int.ofNat 20750608901027, Int.ofNat 19707465438579, Int.negSucc 52554609318127, Int.ofNat 97314576650466, Int.negSucc 131044009434544, Int.ofNat 170051249992463, Int.negSucc 193858497996749, Int.ofNat 212234479256255,
    Int.negSucc 212595527322457, Int.ofNat 195847001589239, Int.negSucc 163359325457482, Int.ofNat 107835499408197, Int.negSucc 47430145077146, Int.negSucc 28625054801836, Int.ofNat 91210371919315, Int.negSucc 147348374474608,
    Int.ofNat 173887601255455, Int.negSucc 169148388401571, Int.ofNat 136378514192371, Int.negSucc 67560658687046, Int.negSucc 3191054373446, Int.ofNat 80861187607412, Int.negSucc 127857334348294, Int.ofNat 138740324700091,
    Int.negSucc 115035320040175, Int.ofNat 46955090687391, Int.ofNat 20140690905467, Int.negSucc 82667507231920, Int.ofNat 111761890424183, Int.negSucc 85396074916097, Int.ofNat 43433830948653, Int.ofNat 26087401039061,
    Int.negSucc 72485917959123, Int.ofNat 70841644797580, Int.negSucc 52896547922752, Int.negSucc 431174866975, Int.ofNat 44896925759432, Int.negSucc 33220611671025, Int.ofNat 32285856615110, Int.ofNat 1410671636505,
    Int.negSucc 26877807871744, Int.negSucc 4085601934761, Int.ofNat 647805251834, Int.negSucc 77332336279, Int.ofNat 7389973525, Int.negSucc 589405907, Int.ofNat 46230893, Int.negSucc 2795111,
    Int.negSucc 4104161, Int.ofNat 2883969, Int.ofNat 400719, Int.negSucc 1572205, Int.ofNat 724539, Int.ofNat 229182, Int.negSucc 408264, Int.ofNat 149090,
    Int.ofNat 54864, Int.negSucc 79992, Int.ofNat 29280, Int.ofNat 6612, Int.negSucc 12365, Int.ofNat 5781, Int.negSucc 367, Int.negSucc 1248,
    Int.ofNat 934, Int.negSucc 363, Int.ofNat 53, Int.ofNat 32, Int.negSucc 34, Int.ofNat 15, Int.negSucc 8, Int.ofNat 0
],
  [
    Int.negSucc 11391749219927, Int.ofNat 22001116226964, Int.negSucc 21760644312202, Int.ofNat 19883055774778, Int.negSucc 18553152426645, Int.ofNat 15399360075645, Int.negSucc 12832034511621, Int.ofNat 8238568377384,
    Int.negSucc 4359613884066, Int.negSucc 1588215482322, Int.ofNat 6533303560169, Int.negSucc 13197934340108, Int.ofNat 18365453182245, Int.negSucc 24299709729393, Int.ofNat 28099994454702, Int.negSucc 31105992171297,
    Int.ofNat 31492989229509, Int.negSucc 29365629910957, Int.ofNat 24841888865489, Int.negSucc 16912941678734, Int.ofNat 8070880002034, Int.ofNat 3114141908906, Int.negSucc 12554529883744, Int.ofNat 21091634647669,
    Int.negSucc 25410457830286, Int.ofNat 25137254074500, Int.negSucc 20646839836410, Int.ofNat 10801084289080, Int.negSucc 374783912766, Int.negSucc 11155326629785, Int.ofNat 18429487601627, Int.negSucc 20436017589299,
    Int.ofNat 17296441289254, Int.negSucc 7580203062353, Int.negSucc 2327828740368, Int.ofNat 11669770205008, Int.negSucc 16291771488001, Int.ofNat 12812610407008, Int.negSucc 6809400037023, Int.negSucc 3313987043427,
    Int.ofNat 10340569326240, Int.negSucc 10424630409324, Int.ofNat 7981140962381, Int.negSucc 320498424848, Int.negSucc 6302538192851, Int.ofNat 4855150000333, Int.negSucc 4816213324883, Int.negSucc 3383683926,
    Int.ofNat 3779005129612, Int.ofNat 563209084413, Int.negSucc 68469933799, Int.ofNat 6668571613, Int.negSucc 543491963, Int.ofNat 43245590, Int.negSucc 1729107, Int.negSucc 4701743,
    Int.ofNat 2965469, Int.ofNat 660827, Int.negSucc 1863698, Int.ofNat 823659, Int.ofNat 307063, Int.negSucc 513470, Int.ofNat 186714, Int.ofNat 73711,
    Int.negSucc 106971, Int.ofNat 39818, Int.ofNat 9126, Int.negSucc 17428, Int.ofNat 8302, Int.negSucc 539, Int.negSucc 1848, Int.ofNat 1396,
    Int.negSucc 536, Int.ofNat 64, Int.ofNat 62, Int.negSucc 60, Int.ofNat 29, Int.negSucc 14, Int.ofNat 1, Int.negSucc 2
],
  [
    Int.ofNat 1265169101235, Int.negSucc 2447799227703, Int.ofNat 2420978406104, Int.negSucc 2221232603481, Int.ofNat 2077428178269, Int.negSucc 1740398511827, Int.ofNat 1462687261379, Int.negSucc 969425406441,
    Int.ofNat 547919945365, Int.ofNat 94991710832, Int.negSucc 636754537024, Int.ofNat 1363857223319, Int.negSucc 1937067752459, Int.ofNat 2593587906882, Int.negSucc 3025314802764, Int.ofNat 3371230039304,
    Int.negSucc 3434789782638, Int.ofNat 3225280363652, Int.negSucc 2750360537290, Int.ofNat 1904383670320, Int.negSucc 946805781935, Int.negSucc 267965609195, Int.ofNat 1308432016666, Int.negSucc 2253663328419,
    Int.ofNat 2749504936110, Int.negSucc 2746982826405, Int.ofNat 2280467752061, Int.negSucc 1228679995247, Int.ofNat 94857845653, Int.ofNat 1164411725189, Int.negSucc 1977929878884, Int.ofNat 2221875765848,
    Int.negSucc 1903216413396, Int.ofNat 866719334008, Int.ofNat 212208102161, Int.negSucc 1236400021127, Int.ofNat 1760674774159, Int.negSucc 1408222192844, Int.ofNat 766844297188, Int.ofNat 326482173963,
    Int.negSucc 1103035611017, Int.ofNat 1133063156910, Int.negSucc 880107236895, Int.ofNat 59489716045, Int.ofNat 665647719650, Int.negSucc 525798732862, Int.ofNat 527661443535, Int.negSucc 12798024283,
    Int.negSucc 399608953087, Int.negSucc 58447536228, Int.ofNat 5803708154, Int.negSucc 483177843, Int.ofNat 38355642, Int.negSucc 340550, Int.negSucc 5021515, Int.ofNat 2729713,
    Int.ofNat 998580, Int.negSucc 2078880, Int.ofNat 854103, Int.ofNat 398994, Int.negSucc 608980, Int.ofNat 217008, Int.ofNat 94761, Int.negSucc 134843,
    Int.ofNat 50931, Int.ofNat 11761, Int.negSucc 23060, Int.ofNat 11276, Int.negSucc 834, Int.negSucc 2520, Int.ofNat 1955, Int.negSucc 760,
    Int.ofNat 89, Int.ofNat 98, Int.negSucc 92, Int.ofNat 47, Int.negSucc 21, Int.ofNat 4, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 107422997391, Int.ofNat 207973520389, Int.negSucc 205939306640, Int.ofNat 189467906665, Int.negSucc 177794620452, Int.ofNat 149870258636, Int.negSucc 126891545187, Int.ofNat 85585668263,
    Int.negSucc 50056637165, Int.negSucc 4532920896, Int.ofNat 51048357171, Int.negSucc 113681347327, Int.ofNat 163725258240, Int.negSucc 221077871701, Int.ofNat 259502731154, Int.negSucc 290558721168,
    Int.ofNat 297364129827, Int.negSucc 280588431177, Int.ofNat 240593136907, Int.negSucc 168490482315, Int.ofNat 86003696521, Int.ofNat 18855969591, Int.negSucc 109593640182, Int.ofNat 192285880463,
    Int.negSucc 236722134519, Int.ofNat 238154963860, Int.negSucc 199177882932, Int.ofNat 109449059530, Int.negSucc 11484959342, Int.negSucc 97649408105, Int.ofNat 169313951972, Int.negSucc 191953910180,
    Int.ofNat 165810004434, Int.negSucc 77467474431, Int.negSucc 15850630101, Int.ofNat 104853141785, Int.negSucc 151478940809, Int.ofNat 122592260492, Int.negSucc 67866037552, Int.negSucc 26154344407,
    Int.ofNat 94022259089, Int.negSucc 97882383370, Int.ofNat 76794638370, Int.negSucc 6634645490, Int.negSucc 56335310705, Int.ofNat 45314736895, Int.negSucc 45831553211, Int.ofNat 1904236037,
    Int.ofNat 33853887218, Int.ofNat 4870752717, Int.negSucc 413755788, Int.ofNat 32088815, Int.ofNat 1102018, Int.negSucc 4955433, Int.ofNat 2176663, Int.ofNat 1377185,
    Int.negSucc 2179595, Int.ofNat 795577, Int.ofNat 503131, Int.negSucc 683213, Int.ofNat 232385, Int.ofNat 118519, Int.negSucc 161243, Int.ofNat 61047,
    Int.ofNat 14741, Int.negSucc 28967, Int.ofNat 14484, Int.negSucc 1204, Int.negSucc 3244, Int.ofNat 2594, Int.negSucc 1033, Int.ofNat 126,
    Int.ofNat 137, Int.negSucc 131, Int.ofNat 69, Int.negSucc 31, Int.ofNat 8, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 6735653732, Int.negSucc 13033563424, Int.ofNat 13005636765, Int.negSucc 12040239931, Int.ofNat 11455040203, Int.negSucc 9766832222, Int.ofNat 8420821280, Int.negSucc 5773193837,
    Int.ofNat 3474334638, Int.ofNat 219086907, Int.negSucc 3425243694, Int.ofNat 7820351948, Int.negSucc 11388681929, Int.ofNat 15495174544, Int.negSucc 18289467074, Int.ofNat 20563640812,
    Int.negSucc 21123408901, Int.ofNat 20012468683, Int.negSucc 17237297358, Int.ofNat 12183034854, Int.negSucc 6348240941, Int.negSucc 1082964298, Int.ofNat 7567120524, Int.negSucc 13492642113,
    Int.ofNat 16737350339, Int.negSucc 16936975092, Int.ofNat 14251213571, Int.negSucc 7955501277, Int.ofNat 1008627487, Int.ofNat 6751105109, Int.negSucc 11913296703, Int.ofNat 13610840350,
    Int.negSucc 11838040335, Int.ofNat 5643903070, Int.ofNat 978197070, Int.negSucc 7319832771, Int.ofNat 10702716342, Int.negSucc 8745019905, Int.ofNat 4905504880, Int.ofNat 1735757968,
    Int.negSucc 6590791055, Int.ofNat 6936522526, Int.negSucc 5486900188, Int.ofNat 556272710, Int.ofNat 3923711789, Int.negSucc 3201158059, Int.ofNat 3261390547, Int.negSucc 182005248,
    Int.negSucc 2357723815, Int.negSucc 340886189, Int.ofNat 25194111, Int.ofNat 2281216, Int.negSucc 4449853, Int.ofNat 1377271, Int.ofNat 1730644, Int.negSucc 2136913,
    Int.ofNat 643892, Int.ofNat 611312, Int.negSucc 725322, Int.ofNat 226835, Int.ofNat 144896, Int.negSucc 183615, Int.ofNat 68431, Int.ofNat 18347,
    Int.negSucc 34799, Int.ofNat 17633, Int.negSucc 1563, Int.negSucc 4006, Int.ofNat 3280, Int.negSucc 1337, Int.ofNat 174, Int.ofNat 177,
    Int.negSucc 175, Int.ofNat 94, Int.negSucc 42, Int.ofNat 12, Int.negSucc 5, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 217243942, Int.ofNat 419386050, Int.negSucc 445592353, Int.ofNat 433509894, Int.negSucc 452486101, Int.ofNat 412322599, Int.negSucc 388331937, Int.ofNat 281875461,
    Int.negSucc 182620478, Int.negSucc 9427041, Int.ofNat 186435512, Int.negSucc 440243755, Int.ofNat 652731990, Int.negSucc 897809578, Int.ofNat 1068032709, Int.negSucc 1206986889,
    Int.ofNat 1245767051, Int.negSucc 1186303560, Int.ofNat 1027629203, Int.negSucc 734882517, Int.ofNat 392461006, Int.ofNat 44091561, Int.negSucc 429552232, Int.ofNat 782557894,
    Int.negSucc 980750106, Int.ofNat 1000087060, Int.negSucc 848166843, Int.ofNat 483369618, Int.negSucc 74719976, Int.negSucc 382955505, Int.ofNat 692843760, Int.negSucc 800109980,
    Int.ofNat 702501114, Int.negSucc 344561149, Int.negSucc 44878581, Int.ofNat 420097295, Int.negSucc 625368043, Int.ofNat 518670627, Int.negSucc 297206683, Int.negSucc 90432881,
    Int.ofNat 379276195, Int.negSucc 407192717, Int.ofNat 327614637, Int.negSucc 42602874, Int.negSucc 222113992, Int.ofNat 187248881, Int.negSucc 195641128, Int.ofNat 18175256,
    Int.ofNat 132771960, Int.ofNat 18497906, Int.ofNat 2931691, Int.negSucc 3539889, Int.ofNat 463650, Int.ofNat 1979761, Int.negSucc 1939860, Int.ofNat 414160,
    Int.ofNat 709056, Int.negSucc 726921, Int.ofNat 197560, Int.ofNat 172673, Int.negSucc 199449, Int.ofNat 71513, Int.ofNat 22805, Int.negSucc 40168,
    Int.ofNat 20389, Int.negSucc 1796, Int.negSucc 4785, Int.ofNat 3979, Int.negSucc 1656, Int.ofNat 227, Int.ofNat 220, Int.negSucc 222,
    Int.ofNat 123, Int.negSucc 53, Int.ofNat 17, Int.negSucc 6, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
]
]

private def st_LHA_cc0_p8 : List (List Int) := [
  [
    Int.negSucc 17436996, Int.ofNat 34429803, Int.negSucc 27890798, Int.ofNat 21879974, Int.negSucc 12168007, Int.ofNat 6299390, Int.ofNat 131517, Int.ofNat 212258,
    Int.negSucc 1628601, Int.ofNat 10236778, Int.negSucc 18991786, Int.ofNat 32568739, Int.negSucc 43970445, Int.ofNat 56510254, Int.negSucc 64987303, Int.ofNat 70669882,
    Int.negSucc 71372195, Int.ofNat 65561419, Int.negSucc 55191136, Int.ofNat 36704305, Int.negSucc 16556543, Int.negSucc 8646286, Int.ofNat 30200573, Int.negSucc 48910486,
    Int.ofNat 58934414, Int.negSucc 57623001, Int.ofNat 47462356, Int.negSucc 24728484, Int.ofNat 505049, Int.ofNat 25768751, Int.negSucc 43340233, Int.ofNat 47947181,
    Int.negSucc 41289556, Int.ofNat 18983565, Int.ofNat 4792139, Int.negSucc 26931022, Int.ofNat 39297412, Int.negSucc 32190066, Int.ofNat 18032429, Int.ofNat 5993821,
    Int.negSucc 24826164, Int.ofNat 27074283, Int.negSucc 21748133, Int.ofNat 3325241, Int.ofNat 15128596, Int.negSucc 14956449, Int.ofNat 14599527, Int.negSucc 2077293,
    Int.negSucc 9897434, Int.ofNat 2930516, Int.negSucc 2358900, Int.negSucc 400266, Int.ofNat 2056225, Int.negSucc 1602455, Int.ofNat 139268, Int.ofNat 778183,
    Int.negSucc 683956, Int.ofNat 146013, Int.ofNat 199296, Int.negSucc 206585, Int.ofNat 69209, Int.ofNat 28156, Int.negSucc 44668, Int.ofNat 22414,
    Int.negSucc 1790, Int.negSucc 5570, Int.ofNat 4649, Int.negSucc 1960, Int.ofNat 277, Int.ofNat 264, Int.negSucc 271, Int.ofNat 153,
    Int.negSucc 68, Int.ofNat 22, Int.negSucc 9, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 3592965, Int.negSucc 7458886, Int.ofNat 6303390, Int.negSucc 5953550, Int.ofNat 4555505, Int.negSucc 4520884, Int.ofNat 3838606, Int.negSucc 4900115,
    Int.ofNat 5359665, Int.negSucc 7451851, Int.ofNat 8629300, Int.negSucc 10917386, Int.ofNat 11969337, Int.negSucc 13423735, Int.ofNat 13586362, Int.negSucc 13316179,
    Int.ofNat 12017164, Int.negSucc 9460306, Int.ofNat 6541746, Int.negSucc 2021866, Int.negSucc 1777563, Int.ofNat 6559881, Int.negSucc 9504286, Int.ofNat 11846786,
    Int.negSucc 11953557, Int.ofNat 9808346, Int.negSucc 6478111, Int.ofNat 784264, Int.ofNat 3838666, Int.negSucc 8557500, Int.ofNat 10493784, Int.negSucc 9484195,
    Int.ofNat 6552475, Int.negSucc 506054, Int.negSucc 4368097, Int.ofNat 8218723, Int.negSucc 9190170, Int.ofNat 5501471, Int.negSucc 1225265, Int.negSucc 4514245,
    Int.ofNat 7741481, Int.negSucc 6123674, Int.ofNat 3081947, Int.ofNat 2268075, Int.negSucc 6090244, Int.ofNat 4085287, Int.negSucc 1835166, Int.negSucc 2103374,
    Int.ofNat 4497925, Int.negSucc 1112781, Int.negSucc 1060825, Int.ofNat 1926219, Int.negSucc 1165449, Int.negSucc 136617, Int.ofNat 801555, Int.negSucc 598275,
    Int.ofNat 78043, Int.ofNat 221123, Int.negSucc 203560, Int.ofNat 61192, Int.ofNat 34165, Int.negSucc 47898, Int.ofNat 23423, Int.negSucc 1446,
    Int.negSucc 6338, Int.ofNat 5241, Int.negSucc 2223, Int.ofNat 316, Int.ofNat 308, Int.negSucc 322, Int.ofNat 184, Int.negSucc 84,
    Int.ofNat 28, Int.negSucc 10, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 98221, Int.negSucc 455769, Int.ofNat 505420, Int.negSucc 1025577, Int.ofNat 1291963, Int.negSucc 1915409, Int.ofNat 2257939, Int.negSucc 2831205,
    Int.ofNat 3164403, Int.negSucc 3592995, Int.ofNat 3877369, Int.negSucc 4068848, Int.ofNat 4225649, Int.negSucc 4041600, Int.ofNat 3939265, Int.negSucc 3266877,
    Int.ofNat 2805457, Int.negSucc 1682879, Int.ofNat 884334, Int.ofNat 416702, Int.negSucc 1347836, Int.ofNat 2337845, Int.negSucc 3029250, Int.ofNat 3199476,
    Int.negSucc 3262304, Int.ofNat 2430283, Int.negSucc 1712128, Int.ofNat 301210, Int.ofNat 874837, Int.negSucc 1929709, Int.ofNat 2774515, Int.negSucc 2644185,
    Int.ofNat 2358938, Int.negSucc 1096728, Int.negSucc 291949, Int.ofNat 1523798, Int.negSucc 2663351, Int.ofNat 2509717, Int.negSucc 1837716, Int.ofNat 362430,
    Int.ofNat 1498579, Int.negSucc 2397191, Int.ofNat 2569325, Int.negSucc 1473732, Int.negSucc 600720, Int.ofNat 1896685, Int.negSucc 2436276, Int.ofNat 1556752,
    Int.ofNat 322667, Int.negSucc 1416388, Int.ofNat 1604305, Int.negSucc 690448, Int.negSucc 368167, Int.ofNat 768406, Int.negSucc 478260, Int.ofNat 2964,
    Int.ofNat 234158, Int.negSucc 189935, Int.ofNat 48021, Int.ofNat 40300, Int.negSucc 49496, Int.ofNat 23225, Int.negSucc 720, Int.negSucc 7057,
    Int.ofNat 5711, Int.negSucc 2418, Int.ofNat 335, Int.ofNat 357, Int.negSucc 370, Int.ofNat 215, Int.negSucc 98, Int.ofNat 35,
    Int.negSucc 12, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 749768, Int.negSucc 1034421, Int.ofNat 1129211, Int.negSucc 288858, Int.ofNat 32120, Int.ofNat 1167205, Int.negSucc 1742644, Int.ofNat 3241910,
    Int.negSucc 4066118, Int.ofNat 5711674, Int.negSucc 6625077, Int.ofNat 8103584, Int.negSucc 8809732, Int.ofNat 9632986, Int.negSucc 9718654, Int.ofNat 9333121,
    Int.negSucc 8407271, Int.ofNat 6473834, Int.negSucc 4437866, Int.ofNat 1236676, Int.ofNat 1409208, Int.negSucc 4694132, Int.ofNat 6778961, Int.negSucc 8329786,
    Int.ofNat 8501085, Int.negSucc 6981737, Int.ofNat 4771170, Int.negSucc 832603, Int.negSucc 2415982, Int.ofNat 5741778, Int.negSucc 7338766, Int.ofNat 6817725,
    Int.negSucc 5060052, Int.ofNat 994973, Int.ofNat 2474817, Int.negSucc 5372016, Int.ofNat 6544229, Int.negSucc 4427216, Int.ofNat 1729250, Int.ofNat 2278903,
    Int.negSucc 5018763, Int.ofNat 4582483, Int.negSucc 3068539, Int.negSucc 432500, Int.ofNat 3556615, Int.negSucc 3065403, Int.ofNat 2266210, Int.ofNat 253045,
    Int.negSucc 2499404, Int.ofNat 1151578, Int.negSucc 246884, Int.negSucc 519857, Int.ofNat 678404, Int.negSucc 338041, Int.negSucc 68262, Int.ofNat 235058,
    Int.negSucc 166548, Int.ofNat 31104, Int.ofNat 45797, Int.negSucc 49200, Int.ofNat 21762, Int.ofNat 372, Int.negSucc 7686, Int.ofNat 6023,
    Int.negSucc 2523, Int.ofNat 325, Int.ofNat 406, Int.negSucc 415, Int.ofNat 242, Int.negSucc 111, Int.ofNat 39, Int.negSucc 14,
    Int.ofNat 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3
],
  [
    Int.negSucc 1006967, Int.ofNat 1956539, Int.negSucc 1944387, Int.ofNat 1805837, Int.negSucc 1723613, Int.ofNat 1481981, Int.negSucc 1319768, Int.ofNat 951125,
    Int.negSucc 699742, Int.ofNat 197391, Int.ofNat 132104, Int.negSucc 728536, Int.ofNat 1081177, Int.negSucc 1658239, Int.ofNat 1921400, Int.negSucc 2289524,
    Int.ofNat 2312015, Int.negSucc 2261673, Int.ofNat 1928786, Int.negSucc 1363576, Int.ofNat 718275, Int.ofNat 183463, Int.negSucc 855159, Int.ofNat 1598345,
    Int.negSucc 1857780, Int.ofNat 1883786, Int.negSucc 1472711, Int.ofNat 677960, Int.ofNat 116215, Int.negSucc 1048686, Int.ofNat 1470640, Int.negSucc 1549175,
    Int.ofNat 1119138, Int.negSucc 220048, Int.negSucc 545940, Int.ofNat 1221364, Int.negSucc 1291100, Int.ofNat 716921, Int.negSucc 21946, Int.negSucc 850959,
    Int.ofNat 1141898, Int.negSucc 717035, Int.ofNat 118444, Int.ofNat 700727, Int.negSucc 1005152, Int.ofNat 357891, Int.ofNat 169287, Int.negSucc 754812,
    Int.ofNat 820026, Int.ofNat 104569, Int.negSucc 574524, Int.ofNat 542822, Int.negSucc 195156, Int.negSucc 125364, Int.ofNat 222122, Int.negSucc 135539,
    Int.ofNat 12482, Int.ofNat 49799, Int.negSucc 46900, Int.ofNat 19126, Int.ofNat 1749, Int.negSucc 8176, Int.ofNat 6146, Int.negSucc 2521,
    Int.ofNat 282, Int.ofNat 455, Int.negSucc 454, Int.ofNat 266, Int.negSucc 124, Int.ofNat 44, Int.negSucc 16, Int.ofNat 2,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.negSucc 13149, Int.negSucc 240907, Int.ofNat 176464, Int.negSucc 647319, Int.ofNat 778965, Int.negSucc 1441731, Int.ofNat 1750072, Int.negSucc 2560297,
    Int.ofNat 2994688, Int.negSucc 3846670, Int.ofNat 4301704, Int.negSucc 5004441, Int.ofNat 5306256, Int.negSucc 5589593, Int.ofNat 5517014, Int.negSucc 5102938,
    Int.ofNat 4469963, Int.negSucc 3230343, Int.ofNat 2031033, Int.negSucc 193591, Int.negSucc 1253682, Int.ofNat 2993049, Int.negSucc 4044216, Int.ofNat 4720005,
    Int.negSucc 4695329, Int.ofNat 3691512, Int.negSucc 2424828, Int.ofNat 221422, Int.ofNat 1518602, Int.negSucc 3250794, Int.ofNat 4065105, Int.negSucc 3683959,
    Int.ofNat 2734911, Int.negSucc 519776, Int.negSucc 1330084, Int.ofNat 2868646, Int.negSucc 3559220, Int.ofNat 2449908, Int.negSucc 1090828, Int.negSucc 1042092,
    Int.ofNat 2591898, Int.negSucc 2477272, Int.ofNat 1862891, Int.negSucc 83678, Int.negSucc 1666697, Int.ofNat 1583942, Int.negSucc 1462477, Int.ofNat 261533,
    Int.ofNat 1028841, Int.negSucc 536721, Int.ofNat 382243, Int.negSucc 67136, Int.negSucc 160976, Int.ofNat 195943, Int.negSucc 100123, Int.negSucc 5528,
    Int.ofNat 51558, Int.negSucc 42677, Int.ofNat 15552, Int.ofNat 3270, Int.negSucc 8470, Int.ofNat 6062, Int.negSucc 2410, Int.ofNat 206,
    Int.ofNat 502, Int.negSucc 484, Int.ofNat 283, Int.negSucc 133, Int.ofNat 49, Int.negSucc 18, Int.ofNat 3, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3
],
  [
    Int.ofNat 784099, Int.negSucc 1377460, Int.ofNat 1399894, Int.negSucc 1032954, Int.ofNat 888188, Int.negSucc 335920, Int.ofNat 25364, Int.ofNat 704035,
    Int.negSucc 1159565, Int.ofNat 2010264, Int.negSucc 2542650, Int.ofNat 3377096, Int.negSucc 3845374, Int.ofNat 4427988, Int.negSucc 4619107, Int.ofNat 4654586,
    Int.negSucc 4343560, Int.ofNat 3606259, Int.negSucc 2694190, Int.ofNat 1239912, Int.ofNat 72082, Int.negSucc 1726030, Int.ofNat 2866404, Int.negSucc 3819958,
    Int.ofNat 4067661, Int.negSucc 3561959, Int.ofNat 2596090, Int.negSucc 800818, Int.negSucc 779489, Int.ofNat 2463360, Int.negSucc 3325754, Int.ofNat 3256604,
    Int.negSucc 2509379, Int.ofNat 678865, Int.ofNat 931042, Int.negSucc 2343964, Int.ofNat 2926390, Int.negSucc 2038119, Int.ofNat 873164, Int.ofNat 929883,
    Int.negSucc 2123939, Int.ofNat 1939219, Int.negSucc 1339456, Int.negSucc 154957, Int.ofNat 1436232, Int.negSucc 1123488, Int.ofNat 882086, Int.ofNat 116695,
    Int.negSucc 967674, Int.ofNat 221436, Int.ofNat 32115, Int.negSucc 172135, Int.ofNat 159455, Int.negSucc 64104, Int.negSucc 20760, Int.ofNat 50599,
    Int.negSucc 36831, Int.ofNat 11390, Int.ofNat 4759, Int.negSucc 8526, Int.ofNat 5771, Int.negSucc 2194, Int.ofNat 103, Int.ofNat 547,
    Int.negSucc 505, Int.ofNat 295, Int.negSucc 138, Int.ofNat 51, Int.negSucc 19, Int.ofNat 3, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.negSucc 571554, Int.ofNat 1180626, Int.negSucc 1158546, Int.ofNat 1207537, Int.negSucc 1195871, Int.ofNat 1242830, Int.negSucc 1227926, Int.ofNat 1249568,
    Int.negSucc 1210349, Int.ofNat 1175819, Int.negSucc 1088068, Int.ofNat 966699, Int.negSucc 812849, Int.ofNat 589768, Int.negSucc 374199, Int.ofNat 71480,
    Int.ofNat 164654, Int.negSucc 472547, Int.ofNat 650731, Int.negSucc 847211, Int.ofNat 880853, Int.negSucc 859806, Int.ofNat 713274, Int.negSucc 461978,
    Int.ofNat 204137, Int.ofNat 142645, Int.negSucc 352298, Int.ofNat 565685, Int.negSucc 586599, Int.ofNat 514345, Int.negSucc 354176, Int.ofNat 77622,
    Int.ofNat 104425, Int.negSucc 317015, Int.ofNat 368606, Int.negSucc 324533, Int.ofNat 242279, Int.negSucc 32266, Int.negSucc 81373, Int.ofNat 199174,
    Int.negSucc 252102, Int.ofNat 170144, Int.negSucc 109250, Int.negSucc 21927, Int.ofNat 155254, Int.negSucc 165989, Int.ofNat 190194, Int.negSucc 104026,
    Int.negSucc 35601, Int.ofNat 95031, Int.negSucc 160652, Int.ofNat 117375, Int.negSucc 31219, Int.negSucc 31596, Int.ofNat 46863, Int.negSucc 29859,
    Int.ofNat 7054, Int.ofNat 6035, Int.negSucc 8308, Int.ofNat 5294, Int.negSucc 1891, Int.negSucc 20, Int.ofNat 584, Int.negSucc 516,
    Int.ofNat 298, Int.negSucc 140, Int.ofNat 51, Int.negSucc 20, Int.ofNat 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3
]
]

private def st_LHA_cc0_p9 : List (List Int) := [
  [
    Int.negSucc 39724, Int.negSucc 57663, Int.ofNat 33926, Int.negSucc 286401, Int.ofNat 371272, Int.negSucc 734635, Int.ofNat 916431, Int.negSucc 1368386,
    Int.ofNat 1617747, Int.negSucc 2101498, Int.ofNat 2357757, Int.negSucc 2767259, Int.ofNat 2930706, Int.negSucc 3112654, Int.ofNat 3057412, Int.negSucc 2850613,
    Int.ofNat 2473544, Int.negSucc 1799061, Int.ofNat 1104662, Int.negSucc 85798, Int.negSucc 731891, Int.ofNat 1702179, Int.negSucc 2266629, Int.ofNat 2639001,
    Int.negSucc 2572628, Int.ofNat 2000215, Int.negSucc 1248061, Int.ofNat 15993, Int.ofNat 936663, Int.negSucc 1871337, Int.ofNat 2235056, Int.negSucc 1967869,
    Int.ofNat 1366006, Int.negSucc 120045, Int.negSucc 853710, Int.ofNat 1633101, Int.negSucc 1878496, Int.ofNat 1178175, Int.negSucc 411991, Int.negSucc 719914,
    Int.ofNat 1417540, Int.negSucc 1218715, Int.ofNat 823477, Int.ofNat 133440, Int.negSucc 937229, Int.ofNat 722531, Int.negSucc 618391, Int.negSucc 5407,
    Int.ofNat 562538, Int.negSucc 132271, Int.ofNat 75156, Int.negSucc 4478, Int.negSucc 37236, Int.ofNat 40720, Int.negSucc 22379, Int.ofNat 2959,
    Int.ofNat 6949, Int.negSucc 7816, Int.ofNat 4661, Int.negSucc 1529, Int.negSucc 154, Int.ofNat 612, Int.negSucc 514, Int.ofNat 295,
    Int.negSucc 138, Int.ofNat 51, Int.negSucc 20, Int.ofNat 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.ofNat 360512, Int.negSucc 636302, Int.ofNat 640732, Int.negSucc 472165, Int.ofNat 396928, Int.negSucc 140591, Int.negSucc 13131, Int.ofNat 352824,
    Int.negSucc 574154, Int.ofNat 970222, Int.negSucc 1225414, Int.ofNat 1612492, Int.negSucc 1833269, Int.ofNat 2100454, Int.negSucc 2185353, Int.ofNat 2194980,
    Int.negSucc 2039120, Int.ofNat 1688082, Int.negSucc 1249151, Int.ofNat 567549, Int.ofNat 53539, Int.negSucc 820975, Int.ofNat 1351580, Int.negSucc 1786802,
    Int.ofNat 1892363, Int.negSucc 1650508, Int.ofNat 1192949, Int.negSucc 362780, Int.negSucc 367445, Int.ofNat 1136596, Int.negSucc 1524923, Int.ofNat 1488878,
    Int.negSucc 1142992, Int.ofNat 311399, Int.ofNat 414461, Int.negSucc 1051016, Int.ofNat 1312206, Int.negSucc 915575, Int.ofNat 406427, Int.ofNat 395654,
    Int.negSucc 923572, Int.ofNat 847183, Int.negSucc 607809, Int.negSucc 38445, Int.ofNat 594970, Int.negSucc 452838, Int.ofNat 394475, Int.ofNat 18810,
    Int.negSucc 378055, Int.ofNat 37795, Int.ofNat 14330, Int.negSucc 37775, Int.ofNat 32910, Int.negSucc 15061, Int.negSucc 539, Int.ofNat 7400,
    Int.negSucc 7074, Int.ofNat 3921, Int.negSucc 1137, Int.negSucc 281, Int.ofNat 626, Int.negSucc 500, Int.ofNat 283, Int.negSucc 132,
    Int.ofNat 50, Int.negSucc 19, Int.ofNat 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3
],
  [
    Int.negSucc 293155, Int.ofNat 588461, Int.negSucc 580931, Int.ofNat 576045, Int.negSucc 560673, Int.ofNat 543101, Int.negSucc 513906, Int.ofNat 475088,
    Int.negSucc 424348, Int.ofNat 355593, Int.negSucc 277514, Int.ofNat 175179, Int.negSucc 71770, Int.negSucc 55489, Int.ofNat 167837, Int.negSucc 292863,
    Int.ofNat 380667, Int.negSucc 459204, Int.ofNat 480113, Int.negSucc 467400, Int.ofNat 393877, Int.negSucc 276753, Int.ofNat 127454, Int.ofNat 45432,
    Int.negSucc 192702, Int.ofNat 317244, Int.negSucc 362218, Int.ofNat 345567, Int.negSucc 248848, Int.ofNat 102516, Int.ofNat 53531, Int.negSucc 193444,
    Int.ofNat 258406, Int.negSucc 252707, Int.ofNat 165444, Int.negSucc 36958, Int.negSucc 87085, Int.ofNat 166784, Int.negSucc 170903, Int.ofNat 111159,
    Int.negSucc 13150, Int.negSucc 68008, Int.ofNat 107232, Int.negSucc 93645, Int.ofNat 35679, Int.negSucc 514, Int.negSucc 27160, Int.ofNat 26624,
    Int.negSucc 4898, Int.ofNat 24844, Int.negSucc 34102, Int.ofNat 24379, Int.negSucc 8501, Int.negSucc 3194, Int.ofNat 7359, Int.negSucc 6133,
    Int.ofNat 3130, Int.negSucc 746, Int.negSucc 395, Int.ofNat 623, Int.negSucc 475, Int.ofNat 265, Int.negSucc 125, Int.ofNat 47,
    Int.negSucc 19, Int.ofNat 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.ofNat 91635, Int.negSucc 226570, Int.ofNat 219395, Int.negSucc 299193, Int.ofNat 325362, Int.negSucc 438490, Int.ofNat 491570, Int.negSucc 627846,
    Int.ofNat 694668, Int.negSucc 832180, Int.ofNat 889527, Int.negSucc 991346, Int.ofNat 1005590, Int.negSucc 1022901, Int.ofNat 957197, Int.negSucc 844880,
    Int.ofNat 677536, Int.negSucc 424515, Int.ofNat 175596, Int.ofNat 159994, Int.negSucc 409827, Int.ofNat 689441, Int.negSucc 815697, Int.ofNat 871187,
    Int.negSucc 777206, Int.ofNat 532526, Int.negSucc 249047, Int.negSucc 158676, Int.ofNat 437450, Int.negSucc 685170, Int.ofNat 722764, Int.negSucc 564036,
    Int.ofNat 316083, Int.ofNat 102437, Int.negSucc 382307, Int.ofNat 574301, Int.negSucc 572226, Int.ofNat 286199, Int.negSucc 22084, Int.negSucc 322249,
    Int.ofNat 478487, Int.negSucc 349224, Int.ofNat 184630, Int.ofNat 127466, Int.negSucc 336637, Int.ofNat 215318, Int.negSucc 156945, Int.negSucc 49519,
    Int.ofNat 195235, Int.negSucc 27614, Int.ofNat 16099, Int.negSucc 3146, Int.negSucc 4895, Int.ofNat 6869, Int.negSucc 5069, Int.ofNat 2345,
    Int.negSucc 386, Int.negSucc 482, Int.ofNat 605, Int.negSucc 440, Int.ofNat 242, Int.negSucc 113, Int.ofNat 43, Int.negSucc 16,
    Int.ofNat 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3
],
  [
    Int.ofNat 42444, Int.negSucc 47433, Int.ofNat 49812, Int.ofNat 23783, Int.negSucc 54999, Int.ofNat 164281, Int.negSucc 225775, Int.ofNat 365192,
    Int.negSucc 448231, Int.ofNat 601657, Int.negSucc 687522, Int.ofNat 823075, Int.negSucc 880246, Int.ofNat 950043, Int.negSucc 938007, Int.ofNat 889667,
    Int.negSucc 774574, Int.ofNat 579345, Int.negSucc 361764, Int.ofNat 53381, Int.ofNat 204612, Int.negSucc 506344, Int.ofNat 683504, Int.negSucc 806188,
    Int.ofNat 782257, Int.negSucc 613806, Int.ofNat 375517, Int.negSucc 1279, Int.negSucc 290849, Int.ofNat 574636, Int.negSucc 672407, Int.ofNat 587668,
    Int.negSucc 390368, Int.ofNat 12171, Int.ofNat 274940, Int.negSucc 499975, Int.ofNat 547880, Int.negSucc 324183, Int.ofNat 89589, Int.ofNat 242944,
    Int.negSucc 421210, Int.ofNat 338330, Int.negSucc 208100, Int.negSucc 75696, Int.ofNat 283997, Int.negSucc 187981, Int.ofNat 149807, Int.ofNat 33616,
    Int.negSucc 169806, Int.ofNat 8874, Int.ofNat 763, Int.negSucc 5671, Int.ofNat 6025, Int.negSucc 3967, Int.ofNat 1615, Int.negSucc 79,
    Int.negSucc 538, Int.ofNat 570, Int.negSucc 399, Int.ofNat 216, Int.negSucc 101, Int.ofNat 37, Int.negSucc 16, Int.ofNat 2,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.negSucc 74737, Int.ofNat 133776, Int.negSucc 133018, Int.ofNat 100113, Int.negSucc 83065, Int.ofNat 32102, Int.ofNat 924, Int.negSucc 69112,
    Int.ofNat 115741, Int.negSucc 195728, Int.ofNat 248807, Int.negSucc 327325, Int.ofNat 372589, Int.negSucc 427082, Int.ofNat 443586, Int.negSucc 446079,
    Int.ofNat 412579, Int.negSucc 342219, Int.ofNat 250910, Int.negSucc 114009, Int.negSucc 13156, Int.ofNat 166891, Int.negSucc 273340, Int.ofNat 359793,
    Int.negSucc 378170, Int.ofNat 329047, Int.negSucc 234331, Int.ofNat 69020, Int.ofNat 76736, Int.negSucc 227993, Int.ofNat 301424, Int.negSucc 292587,
    Int.ofNat 220768, Int.negSucc 57067, Int.negSucc 84066, Int.ofNat 206677, Int.negSucc 253216, Int.ofNat 174067, Int.negSucc 75216, Int.negSucc 79298,
    Int.ofNat 176542, Int.negSucc 159014, Int.ofNat 113323, Int.ofNat 9927, Int.negSucc 111556, Int.ofNat 79061, Int.negSucc 71660, Int.negSucc 5624,
    Int.ofNat 68586, Int.ofNat 3211, Int.negSucc 5658, Int.ofNat 4958, Int.negSucc 2909, Int.ofNat 982, Int.ofNat 160, Int.negSucc 559,
    Int.ofNat 523, Int.negSucc 350, Int.ofNat 187, Int.negSucc 88, Int.ofNat 32, Int.negSucc 13, Int.ofNat 1, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3
],
  [
    Int.ofNat 54213, Int.negSucc 108725, Int.ofNat 107335, Int.negSucc 106284, Int.ofNat 103309, Int.negSucc 99933, Int.ofNat 94237, Int.negSucc 87036,
    Int.ofNat 77181, Int.negSucc 64616, Int.ofNat 49536, Int.negSucc 30968, Int.ofNat 11057, Int.ofNat 11968, Int.negSucc 33625, Int.ofNat 56247,
    Int.negSucc 73330, Int.ofNat 87572, Int.negSucc 91974, Int.ofNat 89624, Int.negSucc 75814, Int.ofNat 54164, Int.negSucc 25172, Int.negSucc 7340,
    Int.ofNat 36983, Int.negSucc 61339, Int.ofNat 71787, Int.negSucc 69933, Int.ofNat 51774, Int.negSucc 24054, Int.negSucc 8336, Int.ofNat 37283,
    Int.negSucc 53288, Int.ofNat 54839, Int.negSucc 38191, Int.ofNat 12505, Int.ofNat 15949, Int.negSucc 35842, Int.ofNat 39889, Int.negSucc 29672,
    Int.ofNat 7060, Int.ofNat 13872, Int.negSucc 26406, Int.ofNat 26844, Int.negSucc 13073, Int.ofNat 912, Int.ofNat 9316, Int.negSucc 12108,
    Int.ofNat 5959, Int.negSucc 5069, Int.ofNat 3811, Int.negSucc 1963, Int.ofNat 470, Int.ofNat 325, Int.negSucc 551, Int.ofNat 466,
    Int.negSucc 302, Int.ofNat 157, Int.negSucc 74, Int.ofNat 28, Int.negSucc 11, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0
],
  [
    Int.negSucc 26532, Int.ofNat 59158, Int.negSucc 58293, Int.ofNat 69669, Int.negSucc 73455, Int.ofNat 89451, Int.negSucc 96593, Int.ofNat 115367,
    Int.negSucc 123444, Int.ofNat 141349, Int.negSucc 146464, Int.ofNat 157734, Int.negSucc 154727, Int.ofNat 152236, Int.negSucc 136152, Int.ofNat 114067,
    Int.negSucc 83223, Int.ofNat 41669, Int.negSucc 1530, Int.negSucc 48618, Int.ofNat 83621, Int.negSucc 120379, Int.ofNat 131286, Int.negSucc 130917,
    Int.ofNat 106768, Int.negSucc 62669, Int.ofNat 14817, Int.ofNat 46696, Int.negSucc 83886, Int.ofNat 112944, Int.negSucc 106719, Int.ofNat 72955,
    Int.negSucc 27993, Int.negSucc 36353, Int.ofNat 72746, Int.negSucc 92469, Int.ofNat 79440, Int.negSucc 27972, Int.negSucc 14218, Int.ofNat 62301,
    Int.negSucc 74542, Int.ofNat 45169, Int.negSucc 14230, Int.negSucc 33183, Int.ofNat 56220, Int.negSucc 29934, Int.ofNat 16365, Int.ofNat 15979,
    Int.negSucc 32303, Int.ofNat 2707, Int.negSucc 1174, Int.ofNat 87, Int.ofNat 423, Int.negSucc 516, Int.ofNat 401, Int.negSucc 251,
    Int.ofNat 129, Int.negSucc 60, Int.ofNat 21, Int.negSucc 9, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2
]
]

def st_LHA_cc0_M : List (List Int) := st_LHA_cc0_p0 ++ st_LHA_cc0_p1 ++ st_LHA_cc0_p2 ++ st_LHA_cc0_p3 ++ st_LHA_cc0_p4 ++ st_LHA_cc0_p5 ++ st_LHA_cc0_p6 ++ st_LHA_cc0_p7 ++ st_LHA_cc0_p8 ++ st_LHA_cc0_p9
def st_LHA_cc0 : List (List Int) × Nat := (st_LHA_cc0_M, 379686110935294971327)
private theorem cert_LHA_cc0_join :
    bTube2DEq (bsSum4IntTube2D st_LHA_ccc0 st_LHA_ccc1 st_LHA_ccc2 st_LHA_ccc3) st_LHA_cc0 = true := by decide +kernel

theorem cert_LHA_cc0 :
    bTube2DEq (fStageC2Half false 0 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) st_LHA_cc0 = true := by
  unfold fStageC2Half
  simp only [Nat.add_eq, Nat.reduceAdd]
  with_reducible rw [eq_of_bTube2DEq cert_LHA_ccc0, eq_of_bTube2DEq cert_LHA_ccc1, eq_of_bTube2DEq cert_LHA_ccc2, eq_of_bTube2DEq cert_LHA_ccc3]
  exact cert_LHA_cc0_join

end TruthMines.UnconditionalPrimeGaps

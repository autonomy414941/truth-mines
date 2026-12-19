import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_Cd_l3a3

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_LL_l3a_c4_fst_p0 : List (List Int) := [
  [
    Int.ofNat 1847433583134, Int.negSucc 9352928909700, Int.ofNat 12218491989587, Int.ofNat 1734080667132, Int.negSucc 17324180865456, Int.ofNat 15048753022120, Int.negSucc 967188617476, Int.negSucc 7325896001785,
    Int.ofNat 5571874357589, Int.negSucc 1086033428560, Int.negSucc 952815303464, Int.ofNat 877895887505, Int.negSucc 374612351731, Int.ofNat 101791448716, Int.negSucc 18861582499, Int.ofNat 2292553475,
    Int.negSucc 134857820, Int.ofNat 111689592, Int.ofNat 844283, Int.negSucc 113181262, Int.ofNat 4956371, Int.ofNat 76619886, Int.negSucc 27718255, Int.negSucc 48490830,
    Int.ofNat 28501361, Int.ofNat 34527364, Int.negSucc 13616997, Int.negSucc 22816611, Int.ofNat 1043295, Int.ofNat 11655259, Int.ofNat 3658295, Int.negSucc 4008803,
    Int.negSucc 3577936, Int.ofNat 377709, Int.ofNat 2277323, Int.ofNat 718894, Int.negSucc 1279306, Int.negSucc 741785, Int.ofNat 769275, Int.ofNat 475974,
    Int.negSucc 518614, Int.negSucc 196643, Int.ofNat 330062, Int.negSucc 6243, Int.negSucc 162542, Int.ofNat 75641, Int.ofNat 37034, Int.negSucc 40571,
    Int.ofNat 8604, Int.ofNat 9993, Int.ofNat 14507, Int.negSucc 30768, Int.ofNat 18097, Int.ofNat 26882, Int.negSucc 63481, Int.ofNat 78739
],
  [
    Int.ofNat 5800650908579, Int.negSucc 24309151993435, Int.ofNat 27775198335203, Int.ofNat 9175153590662, Int.negSucc 44454205026769, Int.ofNat 32823560726688, Int.ofNat 3460118635850, Int.negSucc 20227400864413,
    Int.ofNat 12215329952889, Int.negSucc 389884625871, Int.negSucc 3710983025822, Int.ofNat 2654217055076, Int.negSucc 1038007897045, Int.ofNat 267880061392, Int.negSucc 47766394890, Int.ofNat 5477526003,
    Int.negSucc 333233729, Int.ofNat 353920195, Int.ofNat 42877246, Int.negSucc 390661574, Int.negSucc 28937237, Int.ofNat 353112570, Int.negSucc 12549030, Int.negSucc 248038390,
    Int.ofNat 6723739, Int.ofNat 136981291, Int.ofNat 11747715, Int.negSucc 58499722, Int.negSucc 15980967, Int.ofNat 17646052, Int.ofNat 10386511, Int.negSucc 2067921,
    Int.negSucc 4362536, Int.negSucc 1745850, Int.ofNat 1105817, Int.ofNat 1756690, Int.ofNat 9271, Int.negSucc 1116604, Int.negSucc 170722, Int.ofNat 650394,
    Int.ofNat 75118, Int.negSucc 364167, Int.ofNat 10068, Int.ofNat 160321, Int.negSucc 42623, Int.negSucc 59853, Int.ofNat 38361, Int.ofNat 26921,
    Int.negSucc 31258, Int.ofNat 10703, Int.ofNat 34379, Int.negSucc 41422, Int.ofNat 18611, Int.ofNat 39163, Int.negSucc 73577, Int.ofNat 87980
],
  [
    Int.ofNat 7849622349687, Int.negSucc 29363315860600, Int.ofNat 30190283932007, Int.ofNat 15021195862038, Int.negSucc 53212496827111, Int.ofNat 34340408094968, Int.ofNat 9220007327349, Int.negSucc 25433546810318,
    Int.ofNat 12842010903313, Int.ofNat 1582107842246, Int.negSucc 5524291558266, Int.ofNat 3520362551718, Int.negSucc 1308121885025, Int.ofNat 326374639603, Int.negSucc 56631930714, Int.ofNat 6209677302,
    Int.negSucc 394257415, Int.ofNat 471792816, Int.ofNat 93225947, Int.negSucc 539835100, Int.negSucc 78696254, Int.ofNat 547856602, Int.ofNat 43263655, Int.negSucc 399662119,
    Int.negSucc 54860040, Int.ofNat 204805489, Int.ofNat 57557288, Int.negSucc 69776526, Int.negSucc 36701496, Int.ofNat 10358376, Int.ofNat 13817459, Int.ofNat 4794207,
    Int.negSucc 1180724, Int.negSucc 4556524, Int.negSucc 2778244, Int.ofNat 2100352, Int.ofNat 2886921, Int.negSucc 702460, Int.negSucc 2079782, Int.ofNat 316027,
    Int.ofNat 1313820, Int.negSucc 334335, Int.negSucc 709976, Int.ofNat 353639, Int.ofNat 267198, Int.negSucc 292743, Int.negSucc 591, Int.ofNat 145259,
    Int.negSucc 84977, Int.ofNat 875, Int.ofNat 40055, Int.negSucc 19803, Int.ofNat 321, Int.ofNat 21548, Int.negSucc 12818, Int.ofNat 9290
],
  [
    Int.ofNat 8113852307534, Int.negSucc 30805842758161, Int.ofNat 32154663877688, Int.ofNat 15198951202560, Int.negSucc 55901567551608, Int.ofNat 36788406650261, Int.ofNat 8955815157524, Int.negSucc 26544979248241,
    Int.ofNat 13749167372449, Int.ofNat 1365913443318, Int.negSucc 5647199381479, Int.ofNat 3648716805874, Int.negSucc 1364763440013, Int.ofNat 342057014787, Int.negSucc 59548320155, Int.ofNat 6581647050,
    Int.negSucc 446340172, Int.ofNat 443636511, Int.ofNat 124555414, Int.negSucc 501114140, Int.negSucc 106588892, Int.ofNat 519403262, Int.ofNat 59724328, Int.negSucc 387656756,
    Int.negSucc 61560076, Int.ofNat 202828835, Int.ofNat 60061213, Int.negSucc 70748739, Int.negSucc 38116027, Int.ofNat 11153232, Int.ofNat 14832205, Int.ofNat 4631397,
    Int.negSucc 1821189, Int.negSucc 4714753, Int.negSucc 2435063, Int.ofNat 2317739, Int.ofNat 2706474, Int.negSucc 873639, Int.negSucc 1967856, Int.ofNat 421780,
    Int.ofNat 1234185, Int.negSucc 381753, Int.negSucc 654270, Int.ofNat 358326, Int.ofNat 235877, Int.negSucc 280724, Int.ofNat 5879, Int.ofNat 139326,
    Int.negSucc 86483, Int.ofNat 6142, Int.ofNat 40431, Int.negSucc 25682, Int.ofNat 6880, Int.ofNat 22514, Int.negSucc 20117, Int.ofNat 19859
],
  [
    Int.ofNat 6429361681598, Int.negSucc 27622523763388, Int.ofNat 32200235919071, Int.ofNat 9685534989423, Int.negSucc 50618296946668, Int.ofNat 38308783131895, Int.ofNat 2984083830253, Int.negSucc 22806266348139,
    Int.ofNat 14249355636462, Int.negSucc 833164187979, Int.negSucc 4020356727697, Int.ofNat 2957209514016, Int.negSucc 1169525216094, Int.ofNat 303978034640, Int.negSucc 54434150695, Int.ofNat 6321630098,
    Int.negSucc 457277737, Int.ofNat 283635511, Int.ofNat 120933540, Int.negSucc 294392075, Int.negSucc 99542592, Int.ofNat 284930882, Int.ofNat 31580992, Int.negSucc 220744805,
    Int.negSucc 13630730, Int.ofNat 132827775, Int.ofNat 20455227, Int.negSucc 60454819, Int.negSucc 20472965, Int.ofNat 18988357, Int.ofNat 12997617, Int.negSucc 2111612,
    Int.negSucc 5758358, Int.negSucc 2250315, Int.ofNat 1759078, Int.ofNat 2292036, Int.negSucc 299752, Int.negSucc 1511361, Int.ofNat 17193, Int.ofNat 892886,
    Int.negSucc 65087, Int.negSucc 478803, Int.ofNat 115740, Int.ofNat 180334, Int.negSucc 106961, Int.negSucc 39927, Int.ofNat 52767, Int.ofNat 16838,
    Int.negSucc 37004, Int.ofNat 23053, Int.ofNat 35622, Int.negSucc 55102, Int.ofNat 34059, Int.ofNat 40524, Int.negSucc 88526, Int.ofNat 110082
],
  [
    Int.ofNat 5371526111409, Int.negSucc 25307446032172, Int.ofNat 31567722263193, Int.ofNat 6454907528259, Int.negSucc 46678092464484, Int.ofNat 38362349357219, Int.negSucc 361617131497, Int.negSucc 20283691683509,
    Int.ofNat 14233119310204, Int.negSucc 2025548733885, Int.negSucc 3043480085596, Int.ofNat 2516468350483, Int.negSucc 1038251986375, Int.ofNat 276826900637, Int.negSucc 50506130029, Int.ofNat 6049089740,
    Int.negSucc 457973392, Int.ofNat 183870428, Int.ofNat 120971976, Int.negSucc 166193943, Int.negSucc 98924656, Int.ofNat 144715178, Int.ofNat 20550018, Int.negSucc 122566863,
    Int.ofNat 9230367, Int.ofNat 91254186, Int.ofNat 447578, Int.negSucc 53413866, Int.negSucc 11339631, Int.ofNat 22729801, Int.ofNat 12044582, Int.negSucc 5625615,
    Int.negSucc 7852304, Int.negSucc 938529, Int.ofNat 3997694, Int.ofNat 2275483, Int.negSucc 1909190, Int.negSucc 1854540, Int.ofNat 1082871, Int.ofNat 1149196,
    Int.negSucc 764794, Int.negSucc 533560, Int.ofNat 532751, Int.ofNat 85421, Int.negSucc 294431, Int.ofNat 90866, Int.ofNat 78628, Int.negSucc 50228,
    Int.negSucc 10248, Int.ofNat 32408, Int.ofNat 33035, Int.negSucc 71538, Int.ofNat 49430, Int.ofNat 49665, Int.negSucc 124960, Int.ofNat 158306
],
  [
    Int.ofNat 6686589560642, Int.negSucc 28394570789169, Int.ofNat 32788512423266, Int.ofNat 10325517055590, Int.negSucc 51993205825965, Int.ofNat 38887031311224, Int.ofNat 3540350020904, Int.negSucc 23541496777013,
    Int.ofNat 14471781305439, Int.negSucc 665370922455, Int.negSucc 4230320601935, Int.ofNat 3069516639882, Int.negSucc 1207421619969, Int.ofNat 312791667194, Int.negSucc 55829569781, Int.ofNat 6469062212,
    Int.negSucc 512111213, Int.ofNat 234077422, Int.ofNat 173264961, Int.negSucc 230519858, Int.negSucc 150598117, Int.ofNat 251303661, Int.ofNat 73451318, Int.negSucc 213435952,
    Int.negSucc 42108059, Int.ofNat 132483182, Int.ofNat 36155676, Int.negSucc 58952975, Int.negSucc 27067826, Int.ofNat 16723243, Int.ofNat 14732132, Int.negSucc 467010,
    Int.negSucc 5635239, Int.negSucc 3042241, Int.ofNat 1237953, Int.ofNat 2570039, Int.ofNat 137615, Int.negSucc 1591491, Int.negSucc 270574, Int.ofNat 932327,
    Int.ofNat 109504, Int.negSucc 523596, Int.ofNat 29077, Int.ofNat 225666, Int.negSucc 81398, Int.negSucc 72420, Int.ofNat 52119, Int.ofNat 32508,
    Int.negSucc 49471, Int.ofNat 27496, Int.ofNat 36218, Int.negSucc 57428, Int.ofNat 39010, Int.ofNat 35301, Int.negSucc 80686, Int.ofNat 101885
],
  [
    Int.ofNat 8554776722104, Int.negSucc 32863401013807, Int.ofNat 34694988092409, Int.ofNat 15768418041770, Int.negSucc 59712120833256, Int.ofNat 39867802116067, Int.ofNat 8983331281050, Int.negSucc 28220420971220,
    Int.ofNat 14898868378606, Int.ofNat 1218230560770, Int.negSucc 5905587433878, Int.ofNat 3857356690479, Int.negSucc 1450168218758, Int.ofNat 364770501739, Int.negSucc 63571895291, Int.ofNat 7100962565,
    Int.negSucc 607281846, Int.ofNat 281825692, Int.ofNat 263738378, Int.negSucc 294223631, Int.negSucc 236974884, Int.ofNat 381727138, Int.ofNat 155730275, Int.negSucc 331206860,
    Int.negSucc 117019951, Int.ofNat 186414261, Int.ofNat 86673457, Int.negSucc 65346623, Int.negSucc 48990432, Int.ofNat 7841366, Int.ofNat 18407470, Int.ofNat 6917621,
    Int.negSucc 2515285, Int.negSucc 6044305, Int.negSucc 2612304, Int.ofNat 3004113, Int.ofNat 2983027, Int.negSucc 1230632, Int.negSucc 2148360, Int.ofNat 628701,
    Int.ofNat 1324196, Int.negSucc 506370, Int.negSucc 672504, Int.ofNat 418288, Int.ofNat 216475, Int.negSucc 299283, Int.ofNat 13582, Int.ofNat 148768,
    Int.negSucc 105256, Int.ofNat 22578, Int.ofNat 38226, Int.negSucc 36345, Int.ofNat 25438, Int.ofNat 12681, Int.negSucc 15592, Int.ofNat 20011
]
]

private def cd_LL_l3a_c4_fst_p1 : List (List Int) := [
  [
    Int.ofNat 7629559507465, Int.negSucc 29628125690475, Int.ofNat 31603570835238, Int.ofNat 13846270310494, Int.negSucc 53894928568538, Int.ofNat 36457220696843, Int.ofNat 7625019647570, Int.negSucc 25359478258233,
    Int.ofNat 13622742476784, Int.ofNat 900463396894, Int.negSucc 5225523125701, Int.ofNat 3448381244332, Int.negSucc 1302563383231, Int.ofNat 328716150796, Int.negSucc 57371203742, Int.ofNat 6463623184,
    Int.negSucc 626680505, Int.ofNat 138108290, Int.ofNat 314817350, Int.negSucc 121597937, Int.negSucc 283825038, Int.ofNat 238369389, Int.ofNat 189808955, Int.negSucc 245699670,
    Int.negSucc 130462889, Int.ofNat 148058758, Int.ofNat 87679027, Int.negSucc 52461612, Int.negSucc 47261430, Int.ofNat 4946863, Int.ofNat 17598770, Int.ofNat 7095302,
    Int.negSucc 2624904, Int.negSucc 5887722, Int.negSucc 2218940, Int.ofNat 2967534, Int.ofNat 2617874, Int.negSucc 1270292, Int.negSucc 1878989, Int.ofNat 661305,
    Int.ofNat 1146783, Int.negSucc 500389, Int.negSucc 566962, Int.ofNat 383703, Int.ofNat 168172, Int.negSucc 260266, Int.ofNat 15478, Int.ofNat 130734,
    Int.negSucc 100078, Int.ofNat 30162, Int.ofNat 29481, Int.negSucc 36288, Int.ofNat 33012, Int.ofNat 4171, Int.negSucc 10164, Int.ofNat 17165
],
  [
    Int.ofNat 3425994191578, Int.negSucc 16066685253448, Int.ofNat 19962404039050, Int.ofNat 4213531964897, Int.negSucc 29655590569340, Int.ofNat 24234688477587, Int.negSucc 82780679072, Int.negSucc 12932106212925,
    Int.ofNat 9004559686939, Int.negSucc 1236905049895, Int.negSucc 1960957015705, Int.ofNat 1607523071272, Int.negSucc 661340970911, Int.ofNat 176107473497, Int.negSucc 31928788745, Int.ofNat 3882206143,
    Int.negSucc 479526495, Int.negSucc 151936837, Int.ofNat 273756635, Int.ofNat 226003395, Int.negSucc 245813204, Int.negSucc 133142116, Int.ofNat 151156913, Int.ofNat 23469657,
    Int.negSucc 74335599, Int.ofNat 20624125, Int.ofNat 37032379, Int.negSucc 18468608, Int.negSucc 20435134, Int.ofNat 6476999, Int.ofNat 10859875, Int.ofNat 493140,
    Int.negSucc 4884428, Int.negSucc 2377506, Int.ofNat 1779115, Int.ofNat 2119332, Int.negSucc 599361, Int.negSucc 1431949, Int.ofNat 312580, Int.ofNat 860064,
    Int.negSucc 268071, Int.negSucc 434218, Int.ofNat 243521, Int.ofNat 120937, Int.negSucc 172653, Int.ofNat 20957, Int.ofNat 47855, Int.negSucc 10715,
    Int.negSucc 32364, Int.ofNat 41274, Int.ofNat 10448, Int.negSucc 48560, Int.ofNat 51265, Int.ofNat 8427, Int.negSucc 52588, Int.ofNat 75994
],
  [
    Int.negSucc 890022386568, Int.negSucc 147528294582, Int.ofNat 3839214620693, Int.negSucc 4221992927174, Int.negSucc 834089668438, Int.ofNat 6001907695667, Int.negSucc 5454478539315, Int.ofNat 936762252381,
    Int.ofNat 2178117100562, Int.negSucc 2243994977234, Int.ofNat 1110710257765, Int.negSucc 324452973855, Int.ofNat 52009574804, Int.negSucc 1104573112, Int.negSucc 1326457552, Int.ofNat 533148337,
    Int.negSucc 226057900, Int.negSucc 353554393, Int.ofNat 178626689, Int.ofNat 453564542, Int.negSucc 162185068, Int.negSucc 390789003, Int.ofNat 95891668, Int.ofNat 225053158,
    Int.negSucc 24774162, Int.negSucc 84775617, Int.negSucc 3888503, Int.ofNat 15869351, Int.ofNat 2934922, Int.ofNat 3287912, Int.ofNat 2784804, Int.negSucc 3416077,
    Int.negSucc 4576715, Int.ofNat 599477, Int.ofNat 3712270, Int.ofNat 860339, Int.negSucc 2470433, Int.negSucc 1053525, Int.ofNat 1633083, Int.ofNat 701863,
    Int.negSucc 1102470, Int.negSucc 246442, Int.ofNat 695681, Int.negSucc 91907, Int.negSucc 343041, Int.ofNat 201101, Int.ofNat 52659, Int.negSucc 101429,
    Int.ofNat 21912, Int.ofNat 37256, Int.negSucc 8175, Int.negSucc 40159, Int.ofNat 48854, Int.ofNat 3819, Int.negSucc 57343, Int.ofNat 83730
],
  [
    Int.negSucc 2660708546814, Int.ofNat 9708300682643, Int.negSucc 9731396062003, Int.negSucc 5244449412480, Int.ofNat 17535969723886, Int.negSucc 10956125696822, Int.negSucc 3404643020945, Int.ofNat 8463031233857,
    Int.negSucc 4094981789724, Int.negSucc 675112262385, Int.ofNat 1901054244357, Int.negSucc 1185607175420, Int.ofNat 435923357825, Int.negSucc 107915377655, Int.ofNat 18723914180, Int.negSucc 1988880420,
    Int.negSucc 3209765, Int.negSucc 349376718, Int.ofNat 104469627, Int.ofNat 419981745, Int.negSucc 100877203, Int.negSucc 351348092, Int.ofNat 80812083, Int.ofNat 211984878,
    Int.negSucc 35699111, Int.negSucc 96861187, Int.ofNat 5022389, Int.ofNat 33578698, Int.ofNat 3335019, Int.negSucc 8048398, Int.negSucc 2044301, Int.ofNat 714213,
    Int.ofNat 20466, Int.ofNat 396472, Int.ofNat 731557, Int.negSucc 172915, Int.negSucc 745613, Int.negSucc 31840, Int.ofNat 566251, Int.ofNat 48568,
    Int.negSucc 378308, Int.ofNat 20212, Int.ofNat 230057, Int.negSucc 76576, Int.negSucc 109121, Int.ofNat 88316, Int.ofNat 4760, Int.negSucc 43003,
    Int.ofNat 13171, Int.ofNat 15485, Int.negSucc 19006, Int.negSucc 351, Int.ofNat 16919, Int.negSucc 20227, Int.ofNat 14423, Int.negSucc 9519
],
  [
    Int.negSucc 3217892221065, Int.ofNat 15474023279201, Int.negSucc 19576828075025, Int.negSucc 3609415148264, Int.ofNat 28559458736640, Int.negSucc 23888103517826, Int.ofNat 652217279076, Int.ofNat 12300238067048,
    Int.negSucc 8850791040143, Int.ofNat 1407205782870, Int.ofNat 1772807064781, Int.negSucc 1511296692374, Int.ofNat 629789939486, Int.negSucc 168843663744, Int.ofNat 31040519010, Int.negSucc 3698913697,
    Int.ofNat 158361639, Int.negSucc 283442671, Int.ofNat 56356747, Int.ofNat 311925160, Int.negSucc 61133866, Int.negSucc 226158167, Int.ofNat 81087409, Int.ofNat 133784930,
    Int.negSucc 62094223, Int.negSucc 77254673, Int.ofNat 26635292, Int.ofNat 42686480, Int.negSucc 2908590, Int.negSucc 19780208, Int.negSucc 5159550, Int.ofNat 6568359,
    Int.ofNat 5131866, Int.negSucc 751190, Int.negSucc 3212908, Int.negSucc 951226, Int.ofNat 1759976, Int.ofNat 1009477, Int.negSucc 1032733, Int.negSucc 647556,
    Int.ofNat 691499, Int.ofNat 270037, Int.negSucc 435613, Int.ofNat 2465, Int.ofNat 210327, Int.negSucc 94324, Int.negSucc 52358, Int.ofNat 51977,
    Int.negSucc 13732, Int.negSucc 7206, Int.negSucc 26951, Int.ofNat 43518, Int.negSucc 18721, Int.negSucc 46957, Int.ofNat 98612, Int.negSucc 118921
],
  [
    Int.negSucc 5654452121947, Int.ofNat 25339194762655, Int.negSucc 30514512610829, Int.negSucc 7731925512971, Int.ofNat 46561695056741, Int.negSucc 36681178559723, Int.negSucc 1262914943829, Int.ofNat 20618093121108,
    Int.negSucc 13621284482693, Int.ofNat 1360382566549, Int.ofNat 3384074792158, Int.negSucc 2620593265512, Int.ofNat 1056752066022, Int.negSucc 277939266086, Int.ofNat 50272105857, Int.negSucc 5897650422,
    Int.ofNat 368395258, Int.negSucc 322892965, Int.negSucc 44537760, Int.ofNat 339960997, Int.ofNat 31815050, Int.negSucc 288693000, Int.ofNat 19450083, Int.ofNat 203897280,
    Int.negSucc 21084546, Int.negSucc 122750086, Int.negSucc 813728, Int.ofNat 60688404, Int.ofNat 12471960, Int.negSucc 22724096, Int.negSucc 11494597, Int.ofNat 4928414,
    Int.ofNat 6624157, Int.ofNat 1041197, Int.negSucc 2935417, Int.negSucc 2017343, Int.ofNat 1177124, Int.ofNat 1555984, Int.negSucc 591364, Int.negSucc 956590,
    Int.ofNat 436576, Int.ofNat 472242, Int.negSucc 329630, Int.negSucc 118826, Int.ofNat 196670, Int.negSucc 30380, Int.negSucc 66187, Int.ofNat 21694,
    Int.ofNat 15505, Int.negSucc 18967, Int.negSucc 39419, Int.ofNat 62540, Int.negSucc 34173, Int.negSucc 52817, Int.ofNat 114164, Int.negSucc 139822
],
  [
    Int.negSucc 9279561470318, Int.ofNat 37001855363778, Int.negSucc 40474520241184, Int.negSucc 16092338483791, Int.ofNat 67422558648152, Int.negSucc 47113936802385, Int.negSucc 7988792326243, Int.ofNat 31342508895518,
    Int.negSucc 17572633361061, Int.negSucc 509994564597, Int.ofNat 6210649533878, Int.negSucc 4210334057761, Int.ofNat 1609680903069, Int.negSucc 409435880906, Int.ofNat 72052890039, Int.negSucc 8147350555,
    Int.ofNat 634508981, Int.negSucc 373317802, Int.negSucc 225814557, Int.ofNat 391775429, Int.ofNat 201651812, Int.negSucc 440805156, Int.negSucc 118769408, Int.ofNat 360775975,
    Int.ofNat 89233028, Int.negSucc 205308382, Int.negSucc 73418452, Int.ofNat 78761632, Int.ofNat 46275872, Int.negSucc 15528486, Int.negSucc 20011616, Int.negSucc 3833922,
    Int.ofNat 4678251, Int.ofNat 5444893, Int.ofNat 1080587, Int.negSucc 3286889, Int.negSucc 2072978, Int.ofNat 1630581, Int.ofNat 1592483, Int.negSucc 900139,
    Int.negSucc 951633, Int.ofNat 612419, Int.ofNat 439350, Int.negSucc 401119, Int.negSucc 104649, Int.ofNat 240640, Int.negSucc 38522, Int.negSucc 115723,
    Int.ofNat 93703, Int.negSucc 24844, Int.negSucc 49398, Int.ofNat 56155, Int.negSucc 34160, Int.negSucc 32875, Int.ofNat 59641, Int.negSucc 73126
],
  [
    Int.negSucc 9277036900132, Int.ofNat 36052894333327, Int.negSucc 38484490549098, Int.negSucc 16816103404895, Int.ofNat 65585499004454, Int.negSucc 44406303153325, Int.negSucc 9236902331939, Int.ofNat 30850034543705,
    Int.negSucc 16592228462789, Int.negSucc 1078992275459, Int.ofNat 6350147349722, Int.negSucc 4193578962027, Int.ofNat 1584576252014, Int.negSucc 399977578744, Int.ofNat 69816353974, Int.negSucc 7868318728,
    Int.ofNat 768202373, Int.negSucc 159482135, Int.negSucc 388903887, Int.ofNat 135945599, Int.ofNat 352051806, Int.negSucc 281661994, Int.negSucc 237104870, Int.ofNat 295509958,
    Int.ofNat 163050260, Int.negSucc 179255884, Int.negSucc 109089079, Int.ofNat 63609429, Int.ofNat 58594235, Int.negSucc 5863731, Int.negSucc 21799517, Int.negSucc 8770168,
    Int.ofNat 3282398, Int.ofNat 7257955, Int.ofNat 2707381, Int.negSucc 3666741, Int.negSucc 3209183, Int.ofNat 1579844, Int.ofNat 2303018, Int.negSucc 827480,
    Int.negSucc 1402316, Int.ofNat 623421, Int.ofNat 689210, Int.negSucc 473772, Int.negSucc 200756, Int.ofNat 317946, Int.negSucc 20582, Int.negSucc 159003,
    Int.ofNat 122935, Int.negSucc 37512, Int.negSucc 36776, Int.ofNat 46060, Int.negSucc 41766, Int.negSucc 5268, Int.ofNat 13622, Int.negSucc 22601
]
]

private def cd_LL_l3a_c4_fst_p2 : List (List Int) := [
  [
    Int.negSucc 1610311970003, Int.ofNat 6932175853880, Int.negSucc 8071018583015, Int.negSucc 2476456285906, Int.ofNat 12749765248133, Int.negSucc 9604460830409, Int.negSucc 805834652872, Int.ofNat 5772240194254,
    Int.negSucc 3589792232472, Int.ofNat 201597185005, Int.ofNat 1018436394772, Int.negSucc 746810835829, Int.ofNat 295016162003, Int.negSucc 76726369498, Int.ofNat 13496299924, Int.negSucc 1660301857,
    Int.ofNat 390532597, Int.ofNat 322315468, Int.negSucc 316508633, Int.negSucc 412071757, Int.ofNat 290711395, Int.ofNat 260683612, Int.negSucc 207666430, Int.negSucc 95543979,
    Int.ofNat 118494107, Int.ofNat 22346506, Int.negSucc 57410062, Int.negSucc 7337747, Int.ofNat 23911093, Int.ofNat 6500258, Int.negSucc 7911320, Int.negSucc 5174558,
    Int.ofNat 1425675, Int.ofNat 3088543, Int.ofNat 537651, Int.negSucc 1560554, Int.negSucc 729202, Int.ofNat 770970, Int.ofNat 484319, Int.negSucc 429147,
    Int.negSucc 262860, Int.ofNat 262789, Int.ofNat 86625, Int.negSucc 137609, Int.ofNat 15960, Int.ofNat 56743, Int.negSucc 11694, Int.negSucc 31607,
    Int.ofNat 45551, Int.negSucc 36372, Int.ofNat 6375, Int.ofNat 19356, Int.negSucc 38257, Int.ofNat 22745, Int.negSucc 14445, Int.ofNat 5118
],
  [
    Int.ofNat 8047683401076, Int.negSucc 28753780699075, Int.ofNat 28140750985327, Int.ofNat 16352633466400, Int.negSucc 51866777937880, Int.ofNat 31372780281298, Int.ofNat 11134369225896, Int.negSucc 25295412827806,
    Int.ofNat 11749304297870, Int.ofNat 2419209360134, Int.negSucc 5846906044055, Int.ofNat 3577923659072, Int.negSucc 1303044819807, Int.ofNat 320502777049, Int.negSucc 55091843476, Int.ofNat 5854117316,
    Int.negSucc 222133305, Int.ofNat 708105228, Int.negSucc 55185870, Int.negSucc 830274398, Int.ofNat 48799664, Int.ofNat 777185134, Int.negSucc 33415691, Int.negSucc 524162594,
    Int.negSucc 28564969, Int.ofNat 252922030, Int.ofNat 54615188, Int.negSucc 82353882, Int.negSucc 37519328, Int.ofNat 11918022, Int.ofNat 13174092, Int.ofNat 4968837,
    Int.ofNat 243511, Int.negSucc 4412481, Int.negSucc 4031097, Int.ofNat 1688260, Int.ofNat 3769986, Int.negSucc 310041, Int.negSucc 2682974, Int.ofNat 78823,
    Int.ofNat 1712680, Int.negSucc 264135, Int.negSucc 952935, Int.ofNat 398599, Int.ofNat 382146, Int.negSucc 366039, Int.negSucc 11310, Int.ofNat 176091,
    Int.negSucc 87100, Int.negSucc 21510, Int.ofNat 54691, Int.negSucc 12557, Int.negSucc 21524, Int.ofNat 33145, Int.negSucc 9690, Int.negSucc 3704
],
  [
    Int.ofNat 13966372659401, Int.negSucc 56891543298569, Int.ofNat 63426393412356, Int.ofNat 23349490579490, Int.negSucc 103849887410594, Int.ofNat 74331960303239, Int.ofNat 10498293673968, Int.negSucc 47846215596053,
    Int.ofNat 27705969034135, Int.ofNat 52399914902, Int.negSucc 9179209807084, Int.ofNat 6362369091313, Int.negSucc 2455888809708, Int.ofNat 628601010614, Int.negSucc 111153549556, Int.ofNat 12690240470,
    Int.negSucc 1006764903, Int.ofNat 519588285, Int.ofNat 359321231, Int.negSucc 538569505, Int.negSucc 311328910, Int.ofNat 604751653, Int.ofNat 166331703, Int.negSucc 501112553,
    Int.negSucc 111204062, Int.ofNat 292632333, Int.ofNat 92334138, Int.negSucc 117770576, Int.negSucc 61657094, Int.ofNat 26746492, Int.ofNat 28942719, Int.ofNat 3378819,
    Int.negSucc 8311992, Int.negSucc 7371853, Int.negSucc 162808, Int.ofNat 4943485, Int.ofNat 2053037, Int.negSucc 2649648, Int.negSucc 1694267, Int.ofNat 1481869,
    Int.ofNat 986130, Int.negSucc 927732, Int.negSucc 411851, Int.ofNat 530343, Int.ofNat 57406, Int.negSucc 283158, Int.ofNat 67269, Int.ofNat 138703,
    Int.negSucc 125952, Int.ofNat 45061, Int.ofNat 67558, Int.negSucc 88226, Int.ofNat 58477, Int.ofNat 52411, Int.negSucc 106693, Int.ofNat 134014
],
  [
    Int.ofNat 4598014508545, Int.negSucc 19180625279280, Int.ofNat 21814030030535, Int.ofNat 7382899485985, Int.negSucc 35093523870108, Int.ofNat 25738854994723, Int.ofNat 2915015541497, Int.negSucc 16021917012742,
    Int.ofNat 9591418852504, Int.negSucc 242199757676, Int.negSucc 2965337839619, Int.ofNat 2106819605075, Int.negSucc 821727528526, Int.ofNat 211810454256, Int.negSucc 37490896539, Int.ofNat 4363587091,
    Int.negSucc 526414500, Int.negSucc 98525402, Int.ofNat 312527355, Int.ofNat 171027767, Int.negSucc 294860753, Int.negSucc 42562464, Int.ofNat 208433435, Int.negSucc 58142708,
    Int.negSucc 131251902, Int.ofNat 61277008, Int.ofNat 77338838, Int.negSucc 26770350, Int.negSucc 39469519, Int.ofNat 2652717, Int.ofNat 15663115, Int.ofNat 4835510,
    Int.negSucc 3853228, Int.negSucc 4482355, Int.negSucc 392287, Int.ofNat 2681195, Int.ofNat 1166064, Int.negSucc 1444211, Int.negSucc 874518, Int.ofNat 842414,
    Int.ofNat 472829, Int.negSucc 527585, Int.negSucc 152015, Int.ofNat 281978, Int.negSucc 28867, Int.negSucc 119109, Int.ofNat 41259, Int.ofNat 53542,
    Int.negSucc 68736, Int.ofNat 38274, Int.ofNat 24312, Int.negSucc 52405, Int.ofNat 50533, Int.ofNat 5081, Int.negSucc 34388, Int.ofNat 50972
],
  [
    Int.negSucc 1340344436773, Int.negSucc 2414936893306, Int.ofNat 10360912980680, Int.negSucc 7941903717359, Int.negSucc 5596593914254, Int.ofNat 15287011237437, Int.negSucc 10993874838504, Int.ofNat 174940102039,
    Int.ofNat 5579927818529, Int.negSucc 4685630325379, Int.ofNat 1979580248561, Int.negSucc 441778349601, Int.ofNat 17614865506, Int.ofNat 20927192951, Int.negSucc 6964769458, Int.ofNat 1591579615,
    Int.negSucc 412097407, Int.negSucc 574842788, Int.ofNat 277751952, Int.ofNat 723073653, Int.negSucc 223429135, Int.negSucc 662658576, Int.ofNat 85044209, Int.ofNat 405945633,
    Int.ofNat 33781067, Int.negSucc 157111297, Int.negSucc 56558398, Int.ofNat 25134725, Int.ofNat 27159695, Int.ofNat 12193500, Int.negSucc 678763, Int.negSucc 10614525,
    Int.negSucc 8786493, Int.ofNat 3102134, Int.ofNat 8509566, Int.ofNat 930499, Int.negSucc 5976193, Int.negSucc 1748812, Int.ofNat 3954352, Int.ofNat 1157226,
    Int.negSucc 2585583, Int.negSucc 286519, Int.ofNat 1535185, Int.negSucc 329088, Int.negSucc 688741, Int.ofNat 467405, Int.ofNat 85573, Int.negSucc 222057,
    Int.ofNat 69843, Int.ofNat 66846, Int.negSucc 32741, Int.negSucc 54803, Int.ofNat 77684, Int.ofNat 8828, Int.negSucc 109682, Int.ofNat 160303
],
  [
    Int.negSucc 14466110316940, Int.ofNat 64250706384981, Int.negSucc 76832073565844, Int.negSucc 20286096806403, Int.ofNat 118055670280724, Int.negSucc 92173796531529, Int.negSucc 4065040355492, Int.ofNat 52506565916366,
    Int.negSucc 34264688806641, Int.ofNat 3123070692006, Int.ofNat 8754145771980, Int.negSucc 6699559447974, Int.ofNat 2689860710178, Int.negSucc 705659376335, Int.ofNat 127207807725, Int.negSucc 14991123640,
    Int.ofNat 1140899911, Int.negSucc 535799566, Int.negSucc 325362539, Int.ofNat 548372256, Int.ofNat 245126146, Int.negSucc 518205766, Int.negSucc 44510080, Int.ofNat 408621134,
    Int.negSucc 20385479, Int.negSucc 261687433, Int.negSucc 4957172, Int.ofNat 131198395, Int.ofNat 26870113, Int.negSucc 47887765, Int.negSucc 25175115, Int.ofNat 9123755,
    Int.ofNat 14739739, Int.ofNat 3327465, Int.negSucc 6606262, Int.negSucc 4946385, Int.ofNat 2720302, Int.ofNat 3607751, Int.negSucc 1402251, Int.negSucc 2130307,
    Int.ofNat 992936, Int.ofNat 1013794, Int.negSucc 709935, Int.negSucc 234934, Int.ofNat 402923, Int.negSucc 61206, Int.negSucc 123831, Int.ofNat 24239,
    Int.ofNat 53346, Int.negSucc 66920, Int.negSucc 57634, Int.ofNat 118700, Int.negSucc 84864, Int.negSucc 88639, Int.ofNat 215088, Int.negSucc 274518
],
  [
    Int.negSucc 384276744003, Int.negSucc 895073952320, Int.ofNat 3398370126579, Int.negSucc 2432185236804, Int.negSucc 2007854882477, Int.ofNat 4979377362360, Int.negSucc 3427391079240, Int.negSucc 61933956561,
    Int.ofNat 1822210636631, Int.negSucc 1474347238136, Int.ofNat 601584602339, Int.negSucc 124283115075, Int.negSucc 63216397, Int.ofNat 7893127796, Int.negSucc 2620951434, Int.ofNat 522628457,
    Int.ofNat 95466377, Int.ofNat 153584126, Int.negSucc 159667431, Int.negSucc 225845926, Int.ofNat 199601610, Int.ofNat 88832877, Int.negSucc 216818904, Int.ofNat 13899255,
    Int.ofNat 181567826, Int.negSucc 19155046, Int.negSucc 112668869, Int.negSucc 4249820, Int.ofNat 49851356, Int.ofNat 13738270, Int.negSucc 13208323, Int.negSucc 10505772,
    Int.negSucc 1101100, Int.ofNat 4956334, Int.ofNat 4127509, Int.negSucc 1601324, Int.negSucc 3482660, Int.ofNat 408408, Int.ofNat 2316105, Int.negSucc 255771,
    Int.negSucc 1383811, Int.ofNat 356000, Int.ofNat 664576, Int.negSucc 371640, Int.negSucc 179202, Int.ofNat 249057, Int.negSucc 14457, Int.negSucc 100814,
    Int.ofNat 76355, Int.negSucc 6977, Int.negSucc 34224, Int.ofNat 34484, Int.negSucc 24933, Int.ofNat 10228, Int.negSucc 22883, Int.ofNat 29192
],
  [
    Int.negSucc 798148629462, Int.ofNat 12459973112909, Int.negSucc 22860817939792, Int.ofNat 5334695270104, Int.ofNat 24140383204682, Int.negSucc 30481159458860, Int.ofNat 11087767068052, Int.ofNat 7902466986963,
    Int.negSucc 11227578563653, Int.ofNat 5478465358467, Int.negSucc 764136738006, Int.negSucc 559765940197, Int.ofNat 395070186482, Int.negSucc 130803962132, Int.ofNat 27107609174, Int.negSucc 4011528419,
    Int.ofNat 475121639, Int.ofNat 323742009, Int.negSucc 190968648, Int.negSucc 396678777, Int.ofNat 97270765, Int.ofNat 439971834, Int.ofNat 71420246, Int.negSucc 303755753,
    Int.negSucc 162693250, Int.ofNat 113051012, Int.ofNat 130468908, Int.negSucc 913655, Int.negSucc 56532192, Int.negSucc 26561992, Int.ofNat 7086069, Int.ofNat 17731454,
    Int.ofNat 10202218, Int.negSucc 5714219, Int.negSucc 11141156, Int.negSucc 320756, Int.ofNat 8008368, Int.ofNat 1674351, Int.negSucc 5257033, Int.negSucc 1070717,
    Int.ofNat 3345284, Int.ofNat 107072, Int.negSucc 1880241, Int.ofNat 526696, Int.ofNat 762823, Int.negSucc 586552, Int.negSucc 74604, Int.ofNat 261972,
    Int.negSucc 105858, Int.negSucc 63622, Int.ofNat 49617, Int.ofNat 33502, Int.negSucc 59517, Int.negSucc 22853, Int.ofNat 132790, Int.negSucc 188448
]
]

private def cd_LL_l3a_c4_fst_p3 : List (List Int) := [
  [
    Int.ofNat 6880364698575, Int.negSucc 35752911423910, Int.ofNat 47398231696073, Int.ofNat 5873477433358, Int.negSucc 66412174418705, Int.ofNat 58649359112290, Int.negSucc 4679071003427, Int.negSucc 27879071374108,
    Int.ofNat 21740156061392, Int.negSucc 4584180157635, Int.negSucc 3432085706126, Int.ofNat 3295283325118, Int.negSucc 1422526678221, Int.ofNat 388981789007, Int.negSucc 72311290082, Int.ofNat 8969494638,
    Int.negSucc 634111993, Int.ofNat 264735476, Int.ofNat 96029118, Int.negSucc 296031380, Int.ofNat 273483, Int.ofNat 161680327, Int.negSucc 164012532, Int.negSucc 80183679,
    Int.ofNat 199070796, Int.ofNat 73012684, Int.negSucc 124622575, Int.negSucc 66891747, Int.ofNat 42433347, Int.ofNat 43053173, Int.ofNat 530432, Int.negSucc 18541723,
    Int.negSucc 11767167, Int.ofNat 4050674, Int.ofNat 10238667, Int.ofNat 1376093, Int.negSucc 6722658, Int.negSucc 2088251, Int.ofNat 4244817, Int.ofNat 1262679,
    Int.negSucc 2691593, Int.negSucc 292204, Int.ofNat 1512441, Int.negSucc 336558, Int.negSucc 609836, Int.ofNat 422463, Int.ofNat 80811, Int.negSucc 182225,
    Int.ofNat 68424, Int.ofNat 49041, Int.negSucc 10985, Int.negSucc 48753, Int.ofNat 45531, Int.ofNat 61859, Int.negSucc 174496, Int.ofNat 228434
],
  [
    Int.ofNat 5636124199099, Int.negSucc 23007396383733, Int.ofNat 25712999618861, Int.ofNat 9340354437623, Int.negSucc 41954912860548, Int.ofNat 30131943753420, Int.ofNat 4129340167308, Int.negSucc 19285049148832,
    Int.ofNat 11207117983267, Int.negSucc 5113808920, Int.negSucc 3693838226791, Int.ofNat 2566059949410, Int.negSucc 991552637602, Int.ofNat 254064099570, Int.negSucc 44839177104, Int.ofNat 5075525355,
    Int.negSucc 525250606, Int.ofNat 26327615, Int.ofNat 288058376, Int.ofNat 80167308, Int.negSucc 329034328, Int.ofNat 63134255, Int.ofNat 290537989, Int.negSucc 157905190,
    Int.negSucc 226870121, Int.ofNat 122719868, Int.ofNat 150090563, Int.negSucc 49693721, Int.negSucc 78166378, Int.ofNat 5146678, Int.ofNat 29803212, Int.ofNat 8051257,
    Int.negSucc 6359619, Int.negSucc 7385194, Int.negSucc 1569443, Int.ofNat 4330387, Int.ofNat 2796183, Int.negSucc 2366384, Int.negSucc 2052293, Int.ofNat 1484904,
    Int.ofNat 1104911, Int.negSucc 1014898, Int.negSucc 361515, Int.ofNat 589968, Int.negSucc 56045, Int.negSucc 244477, Int.ofNat 101782, Int.ofNat 81940,
    Int.negSucc 109274, Int.ofNat 36460, Int.ofNat 84926, Int.negSucc 121091, Int.ofNat 80249, Int.ofNat 41989, Int.negSucc 101757, Int.ofNat 125946
],
  [
    Int.negSucc 7476878818477, Int.ofNat 31405615604488, Int.negSucc 35972376652090, Int.negSucc 11713672540791, Int.ofNat 57384793741503, Int.negSucc 42521420811559, Int.negSucc 4303542544467, Int.ofNat 26052113218358,
    Int.negSucc 15798035206078, Int.ofNat 548844976188, Int.ofNat 4765304376640, Int.negSucc 3418492627066, Int.ofNat 1338595640911, Int.negSucc 345769327319, Int.ofNat 61693492981, Int.negSucc 7007825340,
    Int.ofNat 421786633, Int.negSucc 457120328, Int.negSucc 61993591, Int.ofNat 447565622, Int.ofNat 99986087, Int.negSucc 434184983, Int.negSucc 87114397, Int.ofNat 340169922,
    Int.ofNat 93203280, Int.negSucc 200947430, Int.negSucc 85432996, Int.ofNat 85682236, Int.ofNat 56062753, Int.negSucc 22593995, Int.negSucc 26158133, Int.negSucc 468052,
    Int.ofNat 8087130, Int.ofNat 4811154, Int.negSucc 634071, Int.negSucc 3767443, Int.negSucc 1255162, Int.ofNat 2339507, Int.ofNat 1112929, Int.negSucc 1477575,
    Int.negSucc 545251, Int.ofNat 930471, Int.ofNat 92291, Int.negSucc 471589, Int.ofNat 125932, Int.ofNat 161619, Int.negSucc 110360, Int.negSucc 44048,
    Int.ofNat 73021, Int.negSucc 17091, Int.negSucc 96314, Int.ofNat 120166, Int.negSucc 58468, Int.negSucc 79861, Int.ofNat 156535, Int.negSucc 184416
],
  [
    Int.ofNat 282095958560, Int.negSucc 3978374950274, Int.ofNat 7212825912694, Int.negSucc 1638574237977, Int.negSucc 7637378374974, Int.ofNat 9576463886307, Int.negSucc 3448102815385, Int.negSucc 2495783474992,
    Int.ofNat 3505314677240, Int.negSucc 1690439388854, Int.ofNat 220353970906, Int.ofNat 183980327343, Int.negSucc 126384265625, Int.ofNat 41523915032, Int.negSucc 8650736143, Int.ofNat 1189238433,
    Int.negSucc 51767766, Int.ofNat 31887445, Int.negSucc 29484940, Int.negSucc 1025778, Int.ofNat 13117262, Int.negSucc 37854674, Int.negSucc 15405348, Int.ofNat 27484343,
    Int.ofNat 16660099, Int.ofNat 1361224, Int.negSucc 8157097, Int.negSucc 14378994, Int.negSucc 1203863, Int.ofNat 11659515, Int.ofNat 5150188, Int.negSucc 5063262,
    Int.negSucc 4797124, Int.ofNat 777288, Int.ofNat 3145740, Int.ofNat 817628, Int.negSucc 1827863, Int.negSucc 1001384, Int.ofNat 1133690, Int.ofNat 697883,
    Int.negSucc 793139, Int.negSucc 303540, Int.ofNat 533020, Int.negSucc 6824, Int.negSucc 282496, Int.ofNat 134039, Int.ofNat 64841, Int.negSucc 81321,
    Int.ofNat 21069, Int.ofNat 11691, Int.ofNat 25661, Int.negSucc 54178, Int.ofNat 32064, Int.ofNat 37798, Int.negSucc 94474, Int.ofNat 116471
],
  [
    Int.negSucc 3106934002955, Int.ofNat 23676533466413, Int.negSucc 37160628184080, Int.ofNat 2872595516691, Int.ofNat 44813058613297, Int.negSucc 47948953606847, Int.ofNat 11747373825808, Int.ofNat 16745871516252,
    Int.negSucc 17678806741301, Int.ofNat 6557110552019, Int.ofNat 486683995885, Int.negSucc 1643616607082, Int.ofNat 849144635031, Int.negSucc 252957182190, Int.ofNat 49579906004, Int.negSucc 6647737992,
    Int.ofNat 622011427, Int.ofNat 175321884, Int.negSucc 196514544, Int.negSucc 290617864, Int.ofNat 145008136, Int.ofNat 344045482, Int.ofNat 12416746, Int.negSucc 212329590,
    Int.negSucc 103370381, Int.ofNat 44625738, Int.ofNat 81721250, Int.ofNat 35576682, Int.negSucc 25377260, Int.negSucc 39215486, Int.negSucc 8366720, Int.ofNat 19021237,
    Int.ofNat 16087705, Int.negSucc 3702523, Int.negSucc 12680911, Int.negSucc 2452157, Int.ofNat 8118248, Int.ofNat 3247319, Int.negSucc 5179602, Int.negSucc 2127431,
    Int.ofNat 3429614, Int.ofNat 723623, Int.negSucc 2095206, Int.ofNat 287264, Int.ofNat 978415, Int.negSucc 577252, Int.negSucc 165578, Int.ofNat 288800,
    Int.negSucc 82746, Int.negSucc 76190, Int.negSucc 12782, Int.ofNat 123997, Int.negSucc 107454, Int.negSucc 77824, Int.ofNat 253132, Int.negSucc 332331
],
  [
    Int.ofNat 5028628421303, Int.negSucc 33788916566214, Int.ofNat 50671942352441, Int.negSucc 1345975939966, Int.negSucc 63597662485081, Int.ofNat 64704164125497, Int.negSucc 13244198078907, Int.negSucc 24585466988794,
    Int.ofNat 23883232218294, Int.negSucc 7920035157306, Int.negSucc 1421885935240, Int.ofNat 2564321185259, Int.negSucc 1249279931597, Int.ofNat 362713059661, Int.negSucc 70152115370, Int.ofNat 9172481047,
    Int.negSucc 667235914, Int.ofNat 91739495, Int.ofNat 80441128, Int.negSucc 38606078, Int.negSucc 3218415, Int.negSucc 135606584, Int.negSucc 174685871, Int.ofNat 121724802,
    Int.ofNat 233822704, Int.negSucc 1521529, Int.negSucc 154771311, Int.negSucc 64079224, Int.ofNat 52553753, Int.ofNat 57338547, Int.ofNat 4262267, Int.negSucc 27793795,
    Int.negSucc 19193824, Int.ofNat 6558954, Int.ofNat 16317837, Int.ofNat 2131023, Int.negSucc 10700564, Int.negSucc 3531654, Int.ofNat 6818796, Int.ofNat 2303319,
    Int.negSucc 4437357, Int.negSucc 670202, Int.ofNat 2620243, Int.negSucc 473246, Int.negSucc 1156341, Int.ofNat 739920, Int.ofNat 181606, Int.negSucc 359030,
    Int.ofNat 126473, Int.ofNat 74923, Int.ofNat 9428, Int.negSucc 126027, Int.ofNat 101263, Int.ofNat 107974, Int.negSucc 313822, Int.ofNat 405657
],
  [
    Int.ofNat 2048250917484, Int.negSucc 4696632889823, Int.ofNat 1677449303999, Int.ofNat 6079812241488, Int.negSucc 8023426651929, Int.ofNat 492311666123, Int.ofNat 6192809563445, Int.negSucc 4977818107691,
    Int.ofNat 235905321198, Int.ofNat 2189163688517, Int.negSucc 1863015623052, Int.ofNat 857757310866, Int.negSucc 259923412893, Int.ofNat 54834895976, Int.negSucc 7917353898, Int.ofNat 573293067,
    Int.negSucc 207240770, Int.negSucc 111957868, Int.ofNat 228917711, Int.ofNat 191348865, Int.negSucc 274864043, Int.negSucc 12387728, Int.ofNat 286943108, Int.negSucc 92547911,
    Int.negSucc 242220800, Int.ofNat 62957603, Int.ofNat 154294548, Int.negSucc 7614077, Int.negSucc 70278901, Int.negSucc 15696375, Int.ofNat 19343394, Int.ofNat 14378796,
    Int.ofNat 1224943, Int.negSucc 7208759, Int.negSucc 5803834, Int.ofNat 2442015, Int.ofNat 4990366, Int.negSucc 647153, Int.negSucc 3347711, Int.ofNat 377751,
    Int.ofNat 2016047, Int.negSucc 511408, Int.negSucc 986096, Int.ofNat 538543, Int.ofNat 282828, Int.negSucc 373846, Int.ofNat 16729, Int.ofNat 157477,
    Int.negSucc 114086, Int.ofNat 9779, Int.ofNat 49773, Int.negSucc 46277, Int.ofNat 31703, Int.negSucc 10311, Int.ofNat 29013, Int.negSucc 37853
],
  [
    Int.negSucc 6965740669387, Int.ofNat 36241836013499, Int.negSucc 48115432937366, Int.negSucc 5811186849797, Int.ofNat 67223973273181, Int.negSucc 59510954653259, Int.ofNat 4899949412643, Int.ofNat 28144857001711,
    Int.negSucc 22013051564383, Int.ofNat 4669077200818, Int.ofNat 3457162018277, Int.negSucc 3330669475374, Int.ofNat 1439307196159, Int.negSucc 393917001325, Int.ofNat 73160283801, Int.negSucc 8963018318,
    Int.ofNat 736642650, Int.negSucc 108955402, Int.negSucc 229555967, Int.negSucc 16864008, Int.ofNat 242119920, Int.ofNat 14144953, Int.negSucc 135835830, Int.ofNat 64786301,
    Int.ofNat 62845110, Int.negSucc 103335741, Int.negSucc 45093856, Int.ofNat 79957793, Int.ofNat 40153402, Int.negSucc 38237313, Int.negSucc 29423998, Int.ofNat 9576308,
    Int.ofNat 16964368, Int.ofNat 2413372, Int.negSucc 8157700, Int.negSucc 4964652, Int.ofNat 3758428, Int.ofNat 4151675, Int.negSucc 2151898, Int.negSucc 2695553,
    Int.ofNat 1624613, Int.ofNat 1323729, Int.negSucc 1238488, Int.negSucc 261370, Int.ofNat 752717, Int.negSucc 223341, Int.negSucc 208274, Int.ofNat 150081,
    Int.ofNat 16093, Int.negSucc 68689, Int.negSucc 92327, Int.ofNat 191613, Int.negSucc 130333, Int.negSucc 110280, Int.ofNat 289343, Int.negSucc 364514
]
]

private def cd_LL_l3a_c4_fst_p4 : List (List Int) := [
  [
    Int.ofNat 4062061287246, Int.negSucc 27689640722986, Int.ofNat 41786096880029, Int.negSucc 1453620402472, Int.negSucc 52082872259511, Int.ofNat 53409967622042, Int.negSucc 11289053147911, Int.negSucc 20003957908864,
    Int.ofNat 19681348840747, Int.negSucc 6640785038563, Int.negSucc 1081310705522, Int.ofNat 2073841462970, Int.negSucc 1018214294968, Int.ofNat 296677067836, Int.negSucc 57562847620, Int.ofNat 7449224951,
    Int.negSucc 473813818, Int.ofNat 164790219, Int.ofNat 3768768, Int.negSucc 83145951, Int.negSucc 2621710, Int.negSucc 62149955, Int.negSucc 86683387, Int.ofNat 49228798,
    Int.ofNat 117065157, Int.ofNat 34411772, Int.negSucc 69101411, Int.negSucc 68186936, Int.ofNat 11970583, Int.ofNat 49957772, Int.ofNat 15418498, Int.negSucc 21250561,
    Int.negSucc 18453109, Int.ofNat 3463651, Int.ofNat 12990581, Int.ofNat 3054613, Int.negSucc 7824315, Int.negSucc 3755425, Int.ofNat 4879582, Int.ofNat 2517145,
    Int.negSucc 3302536, Int.negSucc 993278, Int.ofNat 2102201, Int.negSucc 145935, Int.negSucc 1038767, Int.ofNat 541745, Int.ofNat 213928, Int.negSucc 296725,
    Int.ofNat 80970, Int.ofNat 58202, Int.ofNat 64644, Int.negSucc 171900, Int.ofNat 112478, Int.ofNat 127494, Int.negSucc 332630, Int.ofNat 417533
],
  [
    Int.ofNat 632119787098, Int.ofNat 4232367324314, Int.negSucc 11383575534265, Int.ofNat 6082496877933, Int.ofNat 8677887397042, Int.negSucc 16058859263816, Int.ofNat 9226922696889, Int.ofNat 1566033710569,
    Int.negSucc 5853300760000, Int.ofNat 4069822890338, Int.negSucc 1385260080247, Int.ofNat 150994344098, Int.ofNat 74703868772, Int.negSucc 41117845622, Int.ofNat 10425248495, Int.negSucc 1736724450,
    Int.ofNat 24072467, Int.negSucc 47346377, Int.ofNat 126081319, Int.ofNat 27550593, Int.negSucc 132222346, Int.ofNat 113075825, Int.ofNat 158128215, Int.negSucc 125289181,
    Int.negSucc 150421459, Int.ofNat 43928725, Int.ofNat 95791129, Int.ofNat 15502298, Int.negSucc 36446148, Int.negSucc 26508874, Int.ofNat 2194369, Int.ofNat 15788248,
    Int.ofNat 8606021, Int.negSucc 5065515, Int.negSucc 8435018, Int.negSucc 88417, Int.ofNat 5818260, Int.ofNat 1335474, Int.negSucc 3759843, Int.negSucc 957642,
    Int.ofNat 2446417, Int.ofNat 218801, Int.negSucc 1436487, Int.ofNat 314884, Int.ofNat 627030, Int.negSucc 432398, Int.negSucc 95254, Int.ofNat 220632,
    Int.negSucc 94990, Int.negSucc 19590, Int.negSucc 8923, Int.ofNat 61625, Int.negSucc 39189, Int.negSucc 61524, Int.ofNat 164573, Int.negSucc 206675
],
  [
    Int.negSucc 2232852393812, Int.ofNat 8026851132109, Int.negSucc 7907194484058, Int.negSucc 4508113738358, Int.ofNat 14488864271546, Int.negSucc 8835008137003, Int.negSucc 3038233867669, Int.ofNat 7049233753959,
    Int.negSucc 3307550461129, Int.negSucc 646921985661, Int.ofNat 1618333436200, Int.negSucc 994828268007, Int.ofNat 363175835886, Int.negSucc 89530707783, Int.ofNat 15320747791, Int.negSucc 1647929181,
    Int.ofNat 166659829, Int.negSucc 44629918, Int.negSucc 96979260, Int.ofNat 27149294, Int.ofNat 106051462, Int.negSucc 81019614, Int.negSucc 95696733, Int.ofNat 92224590,
    Int.ofNat 79731415, Int.negSucc 55169078, Int.negSucc 54227682, Int.ofNat 17017330, Int.ofNat 27226562, Int.ofNat 995528, Int.negSucc 8934265, Int.negSucc 4385704,
    Int.ofNat 629135, Int.ofNat 2882989, Int.ofNat 1682984, Int.negSucc 1261071, Int.negSucc 1675869, Int.ofNat 488420, Int.ofNat 1163824, Int.negSucc 279245,
    Int.negSucc 696953, Int.ofNat 255151, Int.ofNat 332821, Int.negSucc 217541, Int.negSucc 88666, Int.ofNat 141186, Int.negSucc 13216, Int.negSucc 61251,
    Int.ofNat 46818, Int.negSucc 6856, Int.negSucc 23458, Int.ofNat 24059, Int.negSucc 15082, Int.negSucc 4687, Int.ofNat 5916, Int.negSucc 6412
],
  [
    Int.ofNat 1445424799560, Int.negSucc 7961742666904, Int.ofNat 10911954639563, Int.ofNat 870078512793, Int.negSucc 14808148567491, Int.ofNat 13610825991941, Int.negSucc 1595507303259, Int.negSucc 6072742206930,
    Int.ofNat 5025948691732, Int.negSucc 1233864885580, Int.negSucc 652870238471, Int.ofNat 699223779221, Int.negSucc 310472351123, Int.ofNat 86196896687, Int.negSucc 16189321695, Int.ofNat 1997340779,
    Int.negSucc 139938685, Int.ofNat 50825978, Int.ofNat 24155796, Int.negSucc 23102972, Int.negSucc 33309591, Int.ofNat 9316956, Int.ofNat 17387704, Int.negSucc 18077401,
    Int.negSucc 7505367, Int.ofNat 25368742, Int.ofNat 7720486, Int.negSucc 20345069, Int.negSucc 8764373, Int.ofNat 10363931, Int.ofNat 7105179, Int.negSucc 3000042,
    Int.negSucc 4352420, Int.negSucc 314929, Int.ofNat 2206880, Int.ofNat 1148123, Int.negSucc 1063754, Int.negSucc 1025026, Int.ofNat 617679, Int.ofNat 679291,
    Int.negSucc 460346, Int.negSucc 330976, Int.ofNat 343462, Int.ofNat 57818, Int.negSucc 204140, Int.ofNat 67109, Int.ofNat 55955, Int.negSucc 45496,
    Int.ofNat 1116, Int.ofNat 14143, Int.ofNat 26278, Int.negSucc 50599, Int.ofNat 31538, Int.ofNat 32009, Int.negSucc 79505, Int.ofNat 98610
],
  [
    Int.negSucc 396588920211, Int.ofNat 4121504671608, Int.negSucc 7051983086045, Int.ofNat 1197265015103, Int.ofNat 7863745165305, Int.negSucc 9261464230821, Int.ofNat 2934126780310, Int.ofNat 2721852319003,
    Int.negSucc 3398709921416, Int.ofNat 1495931707277, Int.negSucc 97447521867, Int.negSucc 230455921065, Int.ofNat 137949895551, Int.negSucc 43425984681, Int.ofNat 8830222253, Int.negSucc 1197834809,
    Int.ofNat 64862975, Int.negSucc 23099233, Int.ofNat 15582248, Int.ofNat 267674, Int.negSucc 8848188, Int.ofNat 33699198, Int.ofNat 19073856, Int.negSucc 25708806,
    Int.negSucc 22865240, Int.ofNat 171794, Int.ofNat 13374923, Int.ofNat 12163578, Int.negSucc 2067226, Int.negSucc 10357261, Int.negSucc 3461098, Int.ofNat 4689934,
    Int.ofNat 4051779, Int.negSucc 855433, Int.negSucc 2863228, Int.negSucc 623096, Int.ofNat 1731582, Int.ofNat 819343, Int.negSucc 1084568, Int.negSucc 563950,
    Int.ofNat 741241, Int.ofNat 227563, Int.negSucc 479001, Int.ofNat 30057, Int.ofNat 241581, Int.negSucc 125113, Int.negSucc 50925, Int.ofNat 71214,
    Int.negSucc 20389, Int.negSucc 11283, Int.negSucc 16816, Int.ofNat 41149, Int.negSucc 25737, Int.negSucc 29705, Int.ofNat 76635, Int.negSucc 95448
],
  [
    Int.negSucc 88083533499, Int.negSucc 1367740761621, Int.ofNat 3216948831439, Int.negSucc 1426835661359, Int.negSucc 2733169359787, Int.ofNat 4457548404086, Int.negSucc 2290870393351, Int.negSucc 639555851782,
    Int.ofNat 1625620336873, Int.negSucc 1031900414969, Int.ofNat 304346251490, Int.negSucc 5680324715, Int.negSucc 31552682380, Int.ofNat 13665070876, Int.negSucc 3209884203, Int.ofNat 499667235,
    Int.negSucc 18377386, Int.ofNat 3293663, Int.negSucc 20927317, Int.ofNat 10623610, Int.ofNat 17087920, Int.negSucc 37418211, Int.negSucc 21766000, Int.ofNat 31160589,
    Int.ofNat 22718904, Int.negSucc 8490954, Int.negSucc 14364262, Int.negSucc 5006730, Int.ofNat 4391245, Int.ofNat 6484105, Int.ofNat 1150676, Int.negSucc 3453343,
    Int.negSucc 2488435, Int.ofNat 882509, Int.ofNat 2011696, Int.ofNat 243539, Int.negSucc 1296308, Int.negSucc 462216, Int.ofNat 826755, Int.ofNat 326401,
    Int.negSucc 554416, Int.negSucc 115435, Int.ofNat 345389, Int.negSucc 44592, Int.negSucc 165555, Int.ofNat 96930, Int.ofNat 31121, Int.negSucc 53142,
    Int.ofNat 18635, Int.ofNat 6430, Int.ofNat 7941, Int.negSucc 23598, Int.ofNat 14890, Int.ofNat 18111, Int.negSucc 47887, Int.ofNat 59804
],
  [
    Int.ofNat 158605353907, Int.ofNat 239810255258, Int.negSucc 1135338582961, Int.ofNat 921047856121, Int.ofNat 559704259657, Int.negSucc 1683450201760, Int.ofNat 1259968102643, Int.negSucc 59717815559,
    Int.negSucc 609349146850, Int.ofNat 529840763727, Int.negSucc 230604720699, Int.ofNat 54531012269, Int.negSucc 3737841594, Int.negSucc 1910094456, Int.ofNat 744619766, Int.negSucc 154170962,
    Int.ofNat 1600671, Int.ofNat 2903745, Int.ofNat 13463369, Int.negSucc 9716553, Int.negSucc 11686101, Int.ofNat 24222649, Int.ofNat 13382817, Int.negSucc 20416562,
    Int.negSucc 13489502, Int.ofNat 7033735, Int.ofNat 8786173, Int.ofNat 1490231, Int.negSucc 3095784, Int.negSucc 3103521, Int.negSucc 231412, Int.ofNat 1827037,
    Int.ofNat 1185476, Int.negSucc 536500, Int.negSucc 1041415, Int.negSucc 70683, Int.ofNat 694125, Int.ofNat 207124, Int.negSucc 446853, Int.negSucc 149321,
    Int.ofNat 296967, Int.ofNat 47226, Int.negSucc 181657, Int.ofNat 29791, Int.ofNat 84753, Int.negSucc 52881, Int.negSucc 14819, Int.ofNat 28483,
    Int.negSucc 10888, Int.negSucc 2931, Int.negSucc 2990, Int.ofNat 10733, Int.negSucc 6851, Int.negSucc 8547, Int.ofNat 23067, Int.negSucc 28875
],
  [
    Int.negSucc 99298751378, Int.ofNat 38035329033, Int.ofNat 316574968842, Int.negSucc 437123794510, Int.ofNat 18800731605, Int.ofNat 517029145890, Int.negSucc 546299536391, Int.ofNat 139923310037,
    Int.ofNat 185293818598, Int.negSucc 219280812640, Int.ofNat 117504219645, Int.negSucc 37889653405, Int.ofNat 7465636806, Int.negSucc 725210882, Int.negSucc 39880400, Int.ofNat 33417266,
    Int.ofNat 1554560, Int.negSucc 2724972, Int.negSucc 6260517, Int.ofNat 5501196, Int.ofNat 5572952, Int.negSucc 11652955, Int.negSucc 6079426, Int.ofNat 9815051,
    Int.ofNat 6044748, Int.negSucc 3719428, Int.negSucc 4011129, Int.negSucc 290102, Int.ofNat 1511861, Int.ofNat 1212705, Int.negSucc 4954, Int.negSucc 768779,
    Int.negSucc 463995, Int.ofNat 244930, Int.ofNat 432847, Int.ofNat 13993, Int.negSucc 294998, Int.negSucc 77196, Int.ofNat 191075, Int.ofNat 56658,
    Int.negSucc 126289, Int.negSucc 16173, Int.ofNat 76377, Int.negSucc 14253, Int.negSucc 35017, Int.ofNat 22762, Int.ofNat 5807, Int.negSucc 12129,
    Int.ofNat 4872, Int.ofNat 1116, Int.ofNat 925, Int.negSucc 4054, Int.ofNat 2622, Int.ofNat 3310, Int.negSucc 9099, Int.ofNat 11415
]
]

private def cd_LL_l3a_c4_fst_p5 : List (List Int) := [
  [
    Int.ofNat 43429350612, Int.negSucc 50037441208, Int.negSucc 68477077671, Int.ofNat 166411217192, Int.negSucc 73759405358, Int.negSucc 130815355859, Int.ofNat 195873288145, Int.negSucc 79395048591,
    Int.negSucc 46212154175, Int.ofNat 75944568316, Int.negSucc 46620761406, Int.ofNat 17236519756, Int.negSucc 4174863093, Int.ofNat 658146608, Int.negSucc 58250683, Int.negSucc 3417694,
    Int.negSucc 1104251, Int.ofNat 1395459, Int.ofNat 2321705, Int.negSucc 2358250, Int.negSucc 2095821, Int.ofNat 4510108, Int.ofNat 2223745, Int.negSucc 3781249,
    Int.negSucc 2199825, Int.ofNat 1510046, Int.ofNat 1480569, Int.ofNat 10830, Int.negSucc 581686, Int.negSucc 399501, Int.ofNat 27608, Int.ofNat 268864,
    Int.ofNat 153667, Int.negSucc 90569, Int.negSucc 150256, Int.negSucc 931, Int.ofNat 104090, Int.ofNat 24534, Int.negSucc 67724, Int.negSucc 18297,
    Int.ofNat 44593, Int.ofNat 4735, Int.negSucc 26754, Int.ofNat 5429, Int.ofNat 12114, Int.negSucc 8109, Int.negSucc 1926, Int.ofNat 4288,
    Int.negSucc 1780, Int.negSucc 364, Int.negSucc 237, Int.ofNat 1304, Int.negSucc 856, Int.negSucc 1083, Int.ofNat 3030, Int.negSucc 3809
],
  [
    Int.negSucc 14986390977, Int.ofNat 23473015443, Int.ofNat 10626414016, Int.negSucc 52820530279, Int.ofNat 37628546675, Int.ofNat 27430639195, Int.negSucc 59588882925, Int.ofNat 30777270722,
    Int.ofNat 9475522966, Int.negSucc 22497433835, Int.ofNat 15200837068, Int.negSucc 6071316168, Int.ofNat 1609621929, Int.negSucc 290451699, Int.ofNat 34170085, Int.negSucc 899420,
    Int.ofNat 451885, Int.negSucc 530852, Int.negSucc 715412, Int.ofNat 819283, Int.ofNat 651750, Int.negSucc 1457115, Int.negSucc 680272, Int.ofNat 1214091,
    Int.ofNat 672866, Int.negSucc 500924, Int.negSucc 458243, Int.ofNat 18443, Int.ofNat 185259, Int.ofNat 113206, Int.negSucc 14069, Int.negSucc 80080,
    Int.negSucc 43880, Int.ofNat 28093, Int.ofNat 44560, Int.negSucc 607, Int.negSucc 31258, Int.negSucc 6766, Int.ofNat 20408, Int.ofNat 5117,
    Int.negSucc 13401, Int.negSucc 1205, Int.ofNat 7992, Int.negSucc 1720, Int.negSucc 3585, Int.ofNat 2453, Int.ofNat 551, Int.negSucc 1290,
    Int.ofNat 547, Int.ofNat 103, Int.ofNat 50, Int.negSucc 363, Int.ofNat 242, Int.ofNat 305, Int.negSucc 868, Int.ofNat 1094
],
  [
    Int.ofNat 4277742975, Int.negSucc 7770532115, Int.negSucc 790497383, Int.ofNat 14282780403, Int.negSucc 12840332405, Int.negSucc 4775281389, Int.ofNat 15628577523, Int.negSucc 9367671331,
    Int.negSucc 1588740940, Int.ofNat 5781921902, Int.negSucc 4185919215, Int.ofNat 1754252634, Int.negSucc 488584111, Int.ofNat 93827959, Int.negSucc 12181068, Int.ofNat 614734,
    Int.negSucc 139372, Int.ofNat 162639, Int.ofNat 187525, Int.negSucc 238006, Int.negSucc 171972, Int.ofNat 401003, Int.ofNat 177870, Int.negSucc 331911,
    Int.negSucc 176463, Int.ofNat 139885, Int.ofNat 121396, Int.negSucc 9242, Int.negSucc 50101, Int.negSucc 27987, Int.ofNat 4773, Int.ofNat 20631,
    Int.ofNat 10947, Int.negSucc 7458, Int.negSucc 11456, Int.ofNat 327, Int.ofNat 8113, Int.ofNat 1640, Int.negSucc 5311, Int.negSucc 1255,
    Int.ofNat 3480, Int.ofNat 270, Int.negSucc 2067, Int.ofNat 464, Int.ofNat 920, Int.negSucc 640, Int.negSucc 137, Int.ofNat 335,
    Int.negSucc 144, Int.negSucc 25, Int.negSucc 8, Int.ofNat 88, Int.negSucc 60, Int.negSucc 75, Int.ofNat 217, Int.negSucc 274
],
  [
    Int.negSucc 1037946762, Int.ofNat 2054361796, Int.negSucc 162179519, Int.negSucc 3340110546, Int.ofNat 3446877755, Int.ofNat 676547138, Int.negSucc 3574123027, Int.ofNat 2364842113,
    Int.ofNat 209370070, Int.negSucc 1301927442, Int.ofNat 991498697, Int.negSucc 428996257, Int.ofNat 123145111, Int.negSucc 24489397, Int.ofNat 3338905, Int.negSucc 205577,
    Int.ofNat 35152, Int.negSucc 41649, Int.negSucc 42552, Int.ofNat 58937, Int.ofNat 39216, Int.negSucc 95309, Int.negSucc 40368, Int.ofNat 78390,
    Int.ofNat 40231, Int.negSucc 33514, Int.negSucc 27916, Int.ofNat 2895, Int.ofNat 11698, Int.ofNat 6095, Int.negSucc 1273, Int.negSucc 4648,
    Int.negSucc 2406, Int.ofNat 1718, Int.ofNat 2579, Int.negSucc 102, Int.negSucc 1840, Int.negSucc 352, Int.ofNat 1207, Int.ofNat 272,
    Int.negSucc 789, Int.negSucc 54, Int.ofNat 467, Int.negSucc 108, Int.negSucc 207, Int.ofNat 145, Int.ofNat 30, Int.negSucc 76,
    Int.ofNat 33, Int.ofNat 5, Int.ofNat 1, Int.negSucc 19, Int.ofNat 13, Int.ofNat 16, Int.negSucc 47, Int.ofNat 60
],
  [
    Int.ofNat 218353037, Int.negSucc 457389646, Int.ofNat 86953428, Int.ofNat 683930608, Int.negSucc 774566516, Int.negSucc 70363263, Int.ofNat 719347507, Int.negSucc 511201329,
    Int.negSucc 17758539, Int.ofNat 258811428, Int.negSucc 204973116, Int.ofNat 90746866, Int.negSucc 26591796, Int.ofNat 5408966, Int.negSucc 759640, Int.ofNat 51661,
    Int.negSucc 7557, Int.ofNat 9141, Int.ofNat 8472, Int.negSucc 12643, Int.negSucc 7836, Int.ofNat 19798, Int.ofNat 8044, Int.negSucc 16190,
    Int.negSucc 8057, Int.ofNat 6993, Int.ofNat 5632, Int.negSucc 709, Int.negSucc 2388, Int.negSucc 1177, Int.ofNat 283, Int.ofNat 923,
    Int.ofNat 469, Int.negSucc 347, Int.negSucc 512, Int.ofNat 24, Int.ofNat 367, Int.ofNat 67, Int.negSucc 241, Int.negSucc 52,
    Int.ofNat 157, Int.ofNat 9, Int.negSucc 93, Int.ofNat 22, Int.ofNat 41, Int.negSucc 29, Int.negSucc 5, Int.ofNat 15,
    Int.negSucc 6, Int.negSucc 1, Int.negSucc 0, Int.ofNat 3, Int.negSucc 2, Int.negSucc 3, Int.ofNat 9, Int.negSucc 11
],
  [
    Int.negSucc 40304539, Int.ofNat 87788060, Int.negSucc 23093840, Int.negSucc 123745749, Int.ofNat 149564461, Int.ofNat 3394064, Int.negSucc 128441462, Int.ofNat 96187168,
    Int.negSucc 226674, Int.negSucc 45762451, Int.ofNat 37353524, Int.negSucc 16816866, Int.ofNat 4999821, Int.negSucc 1032679, Int.ofNat 147854, Int.negSucc 10657,
    Int.ofNat 1407, Int.negSucc 1751, Int.negSucc 1490, Int.ofNat 2384, Int.ofNat 1380, Int.negSucc 3632, Int.negSucc 1415, Int.ofNat 2952,
    Int.ofNat 1426, Int.negSucc 1284, Int.negSucc 1004, Int.ofNat 144, Int.ofNat 429, Int.ofNat 202, Int.negSucc 53, Int.negSucc 162,
    Int.negSucc 81, Int.ofNat 62, Int.ofNat 90, Int.negSucc 4, Int.negSucc 65, Int.negSucc 11, Int.ofNat 42, Int.ofNat 9,
    Int.negSucc 28, Int.negSucc 1, Int.ofNat 16, Int.negSucc 3, Int.negSucc 7, Int.ofNat 5, Int.ofNat 1, Int.negSucc 2,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 2
],
  [
    Int.ofNat 6506819, Int.negSucc 14362520, Int.ofNat 4126300, Int.ofNat 19836573, Int.negSucc 24518550, Int.negSucc 5437, Int.ofNat 20490366, Int.negSucc 15631980,
    Int.ofNat 234931, Int.ofNat 7274131, Int.negSucc 6003090, Int.ofNat 2718653, Int.negSucc 812333, Int.ofNat 168649, Int.negSucc 24305, Int.ofNat 1783,
    Int.negSucc 222, Int.ofNat 294, Int.ofNat 230, Int.negSucc 399, Int.negSucc 212, Int.ofNat 592, Int.ofNat 218, Int.negSucc 477,
    Int.negSucc 222, Int.ofNat 207, Int.ofNat 157, Int.negSucc 24, Int.negSucc 67, Int.negSucc 31, Int.ofNat 8, Int.ofNat 25,
    Int.ofNat 12, Int.negSucc 9, Int.negSucc 14, Int.ofNat 0, Int.ofNat 10, Int.ofNat 1, Int.negSucc 6, Int.negSucc 1,
    Int.ofNat 4, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 882540, Int.ofNat 1818563, Int.negSucc 288323, Int.negSucc 2786818, Int.ofNat 3071917, Int.ofNat 370013, Int.negSucc 2946293, Int.ofNat 2050066,
    Int.ofNat 102864, Int.negSucc 1063885, Int.ofNat 832698, Int.negSucc 366167, Int.ofNat 106656, Int.negSucc 21552, Int.ofNat 3005, Int.negSucc 199,
    Int.ofNat 25, Int.negSucc 42, Int.negSucc 29, Int.ofNat 59, Int.ofNat 26, Int.negSucc 86, Int.negSucc 27, Int.ofNat 67,
    Int.ofNat 29, Int.negSucc 28, Int.negSucc 20, Int.ofNat 2, Int.ofNat 8, Int.ofNat 4, Int.negSucc 0, Int.negSucc 3,
    Int.negSucc 1, Int.ofNat 1, Int.ofNat 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c4_fst_p6 : List (List Int) := [
  [
    Int.ofNat 80930, Int.negSucc 74269, Int.negSucc 167417, Int.ofNat 324375, Int.negSucc 100491, Int.negSucc 297801, Int.ofNat 389607, Int.negSucc 137866,
    Int.negSucc 105721, Int.ofNat 152793, Int.negSucc 89577, Int.ofNat 31745, Int.negSucc 7264, Int.ofNat 1032, Int.negSucc 67, Int.negSucc 12,
    Int.negSucc 0, Int.ofNat 5, Int.ofNat 2, Int.negSucc 8, Int.negSucc 1, Int.ofNat 11, Int.ofNat 2, Int.negSucc 8,
    Int.negSucc 2, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5624, Int.negSucc 64835, Int.ofNat 113428, Int.negSucc 21845, Int.negSucc 123902, Int.ofNat 149541, Int.negSucc 49962, Int.negSucc 41933,
    Int.ofNat 54779, Int.negSucc 25016, Int.ofNat 2301, Int.ofNat 3389, Int.negSucc 2128, Int.ofNat 680, Int.negSucc 139, Int.ofNat 18,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6451, Int.ofNat 35332, Int.negSucc 48291, Int.negSucc 3989, Int.ofNat 65644, Int.negSucc 60163, Int.ofNat 6902, Int.ofNat 26943,
    Int.negSucc 22194, Int.ofNat 5381, Int.ofNat 2939, Int.negSucc 3114, Int.ofNat 1379, Int.negSucc 382, Int.ofNat 71, Int.negSucc 8,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2575, Int.negSucc 12855, Int.ofNat 16660, Int.ofNat 2523, Int.negSucc 23760, Int.ofNat 20454, Int.negSucc 1141, Int.negSucc 10080,
    Int.ofNat 7560, Int.negSucc 1402, Int.negSucc 1352, Int.ofNat 1218, Int.negSucc 516, Int.ofNat 139, Int.negSucc 25, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 784, Int.ofNat 3820, Int.negSucc 4874, Int.negSucc 841, Int.ofNat 7051, Int.negSucc 5957, Int.ofNat 222, Int.ofNat 3020,
    Int.negSucc 2203, Int.ofNat 369, Int.ofNat 425, Int.negSucc 369, Int.ofNat 154, Int.negSucc 41, Int.ofNat 7, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 200, Int.negSucc 968, Int.ofNat 1228, Int.ofNat 221, Int.negSucc 1786, Int.ofNat 1498, Int.negSucc 45, Int.negSucc 767,
    Int.ofNat 554, Int.negSucc 89, Int.negSucc 110, Int.ofNat 94, Int.negSucc 39, Int.ofNat 10, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 44, Int.ofNat 212, Int.negSucc 268, Int.negSucc 49, Int.ofNat 391, Int.negSucc 327, Int.ofNat 8, Int.ofNat 168,
    Int.negSucc 121, Int.ofNat 19, Int.ofNat 24, Int.negSucc 20, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 8, Int.negSucc 40, Int.ofNat 51, Int.ofNat 9, Int.negSucc 74, Int.ofNat 62, Int.negSucc 1, Int.negSucc 32,
    Int.ofNat 23, Int.negSucc 3, Int.negSucc 4, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def cd_LL_l3a_c4_fst_M : List (List Int) := cd_LL_l3a_c4_fst_p0 ++ cd_LL_l3a_c4_fst_p1 ++ cd_LL_l3a_c4_fst_p2 ++ cd_LL_l3a_c4_fst_p3 ++ cd_LL_l3a_c4_fst_p4 ++ cd_LL_l3a_c4_fst_p5 ++ cd_LL_l3a_c4_fst_p6
def cd_LL_l3a_c4_fst : List (List Int) × Nat := (cd_LL_l3a_c4_fst_M, 266161245218)

private def cd_LL_l3a_c4_snd_p0 : List (List Int) := [
  [
    Int.ofNat 5598835, Int.negSucc 17658416, Int.ofNat 11333705, Int.negSucc 24073405, Int.ofNat 9648852, Int.negSucc 27599841, Int.ofNat 1422890, Int.negSucc 5506263,
    Int.negSucc 9309538, Int.ofNat 34680284, Int.ofNat 462601, Int.negSucc 19941753, Int.ofNat 2149886, Int.ofNat 5500056, Int.negSucc 925844, Int.negSucc 923952,
    Int.ofNat 196302, Int.ofNat 105603, Int.negSucc 26995, Int.negSucc 8608, Int.ofNat 2648, Int.ofNat 510, Int.negSucc 195, Int.negSucc 21,
    Int.ofNat 11, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4130327, Int.ofNat 8871166, Int.negSucc 7927232, Int.ofNat 11309316, Int.negSucc 5419366, Int.ofNat 11916319, Int.ofNat 1918718, Int.ofNat 1173983,
    Int.ofNat 8207381, Int.negSucc 15797098, Int.negSucc 4045789, Int.ofNat 9741501, Int.ofNat 377467, Int.negSucc 2832372, Int.ofNat 156528, Int.ofNat 499523,
    Int.negSucc 56571, Int.negSucc 59872, Int.ofNat 9542, Int.ofNat 5150, Int.negSucc 1049, Int.negSucc 327, Int.ofNat 83, Int.ofNat 15,
    Int.negSucc 5, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11669130, Int.negSucc 36520475, Int.ofNat 23576545, Int.negSucc 49728537, Int.ofNat 19937431, Int.negSucc 56935335, Int.ofNat 2676553, Int.negSucc 11259699,
    Int.negSucc 19521643, Int.ofNat 71638317, Int.ofNat 1288771, Int.negSucc 41258613, Int.ofNat 4315026, Int.ofNat 11394440, Int.negSucc 1886405, Int.negSucc 1916746,
    Int.ofNat 402016, Int.ofNat 219422, Int.negSucc 55444, Int.negSucc 17924, Int.ofNat 5450, Int.ofNat 1065, Int.negSucc 402, Int.negSucc 45,
    Int.ofNat 23, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 983506, Int.negSucc 1133269, Int.negSucc 1322541, Int.negSucc 2505352, Int.ofNat 856663, Int.negSucc 4139509, Int.ofNat 4014417, Int.negSucc 2409950,
    Int.ofNat 3379253, Int.ofNat 3745895, Int.negSucc 4848655, Int.negSucc 1157071, Int.ofNat 2050891, Int.ofNat 96156, Int.negSucc 469216, Int.ofNat 21261,
    Int.ofNat 69301, Int.negSucc 7334, Int.negSucc 7170, Int.ofNat 1114, Int.ofNat 541, Int.negSucc 110, Int.negSucc 30, Int.ofNat 7,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 7428371, Int.negSucc 21974271, Int.ofNat 14824999, Int.negSucc 29635611, Int.ofNat 11988393, Int.negSucc 33551288, Int.ofNat 518787, Int.negSucc 6171270,
    Int.negSucc 12920750, Int.ofNat 42612738, Int.ofNat 2172626, Int.negSucc 24821975, Int.ofNat 2052806, Int.ofNat 6916941, Int.negSucc 1019239, Int.negSucc 1173763,
    Int.ofNat 225973, Int.ofNat 135670, Int.negSucc 31841, Int.negSucc 11217, Int.ofNat 3176, Int.ofNat 678, Int.negSucc 237, Int.negSucc 29,
    Int.ofNat 13, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5564693, Int.negSucc 19689082, Int.ofNat 11976192, Int.negSucc 27633773, Int.ofNat 12233456, Int.negSucc 32704410, Int.ofNat 5609323, Int.negSucc 7974303,
    Int.negSucc 7754553, Int.ofNat 39325978, Int.negSucc 3561700, Int.negSucc 21554343, Int.ofNat 4052136, Int.ofNat 5708745, Int.negSucc 1391051, Int.negSucc 918704,
    Int.ofNat 269317, Int.ofNat 99214, Int.negSucc 34923, Int.negSucc 7444, Int.ofNat 3268, Int.ofNat 384, Int.negSucc 230, Int.negSucc 12,
    Int.ofNat 12, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 10612393, Int.ofNat 36649066, Int.negSucc 21867805, Int.ofNat 50702227, Int.negSucc 19778748, Int.ofNat 59117351, Int.negSucc 5243188, Int.ofNat 12942167,
    Int.ofNat 16552447, Int.negSucc 73471111, Int.ofNat 2127510, Int.ofNat 41628195, Int.negSucc 5634318, Int.negSucc 11351875, Int.ofNat 2165979, Int.ofNat 1886923,
    Int.negSucc 440162, Int.negSucc 213328, Int.ofNat 59076, Int.ofNat 17167, Int.negSucc 5700, Int.negSucc 999, Int.ofNat 415, Int.ofNat 41,
    Int.negSucc 23, Int.negSucc 1, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2334627, Int.ofNat 10325973, Int.negSucc 5355048, Int.ofNat 14879710, Int.negSucc 6393453, Int.ofNat 18108488, Int.negSucc 4458289, Int.ofNat 4998688,
    Int.ofNat 2394937, Int.negSucc 21290335, Int.ofNat 3840232, Int.ofNat 11305891, Int.negSucc 2893678, Int.negSucc 2908951, Int.ofNat 893881, Int.ofNat 453233,
    Int.negSucc 163923, Int.negSucc 46936, Int.ofNat 20493, Int.ofNat 3298, Int.negSucc 1864, Int.negSucc 149, Int.ofNat 128, Int.ofNat 2,
    Int.negSucc 6, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c4_snd_p1 : List (List Int) := [
  [
    Int.ofNat 3221730, Int.negSucc 12461862, Int.ofNat 6809329, Int.negSucc 17527195, Int.ofNat 6662491, Int.negSucc 20813144, Int.ofNat 2710454, Int.negSucc 4992720,
    Int.negSucc 4550111, Int.ofNat 25541904, Int.negSucc 1949075, Int.negSucc 14227552, Int.ofNat 2383800, Int.ofNat 3827474, Int.negSucc 834470, Int.negSucc 627894,
    Int.ofNat 162860, Int.ofNat 69983, Int.negSucc 21321, Int.negSucc 5532, Int.ofNat 2021, Int.ofNat 313, Int.negSucc 145, Int.negSucc 12,
    Int.ofNat 8, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 547288, Int.negSucc 2469399, Int.ofNat 1260079, Int.negSucc 3556282, Int.ofNat 1517650, Int.negSucc 4325198, Int.ofNat 1079221, Int.negSucc 1191046,
    Int.negSucc 544821, Int.ofNat 5085594, Int.negSucc 946698, Int.negSucc 2700362, Int.ofNat 703832, Int.ofNat 694157, Int.negSucc 216587, Int.negSucc 107959,
    Int.ofNat 39634, Int.ofNat 11149, Int.negSucc 4948, Int.negSucc 779, Int.ofNat 449, Int.ofNat 34, Int.negSucc 30, Int.negSucc 0,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 501981, Int.ofNat 2126020, Int.negSucc 1084551, Int.ofNat 3026528, Int.negSucc 1128978, Int.ofNat 3640957, Int.negSucc 576705, Int.ofNat 926666,
    Int.ofNat 643572, Int.negSucc 4429174, Int.ofNat 483036, Int.ofNat 2437356, Int.negSucc 463968, Int.negSucc 649271, Int.ofNat 154307, Int.ofNat 105490,
    Int.negSucc 29385, Int.negSucc 11634, Int.ofNat 3786, Int.ofNat 907, Int.negSucc 354, Int.negSucc 50, Int.ofNat 25, Int.ofNat 1,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 81953, Int.ofNat 348994, Int.negSucc 184875, Int.ofNat 497920, Int.negSucc 212837, Int.ofNat 599683, Int.negSucc 137948, Int.ofNat 158481,
    Int.ofNat 90796, Int.negSucc 710265, Int.ofNat 116762, Int.ofNat 380997, Int.negSucc 92974, Int.negSucc 98777, Int.ofNat 29271, Int.ofNat 15499,
    Int.negSucc 5424, Int.negSucc 1618, Int.ofNat 683, Int.ofNat 115, Int.negSucc 62, Int.negSucc 5, Int.ofNat 4, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 50015, Int.negSucc 225489, Int.ofNat 109825, Int.negSucc 323589, Int.ofNat 119282, Int.negSucc 392596, Int.ofNat 68978, Int.negSucc 103612,
    Int.negSucc 59271, Int.ofNat 474935, Int.negSucc 61423, Int.negSucc 259307, Int.ofNat 53069, Int.ofNat 68637, Int.negSucc 17165, Int.negSucc 11082,
    Int.ofNat 3222, Int.ofNat 1213, Int.negSucc 411, Int.negSucc 93, Int.ofNat 38, Int.ofNat 5, Int.negSucc 2, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8172, Int.negSucc 32514, Int.ofNat 18030, Int.negSucc 45891, Int.ofNat 19684, Int.negSucc 54638, Int.ofNat 11219, Int.negSucc 13716,
    Int.negSucc 10054, Int.ofNat 65284, Int.negSucc 8926, Int.negSucc 35444, Int.ofNat 7913, Int.ofNat 9282, Int.negSucc 2571, Int.negSucc 1472,
    Int.ofNat 484, Int.ofNat 155, Int.negSucc 61, Int.negSucc 11, Int.ofNat 5, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3536, Int.ofNat 16451, Int.negSucc 7832, Int.ofNat 23712, Int.negSucc 8693, Int.ofNat 28900, Int.negSucc 5314, Int.ofNat 7772,
    Int.ofNat 4009, Int.negSucc 34862, Int.ofNat 4839, Int.ofNat 18957, Int.negSucc 4005, Int.negSucc 5001, Int.ofNat 1279, Int.ofNat 805,
    Int.negSucc 238, Int.negSucc 87, Int.ofNat 30, Int.ofNat 6, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 565, Int.ofNat 2132, Int.negSucc 1226, Int.ofNat 2982, Int.negSucc 1282, Int.ofNat 3515, Int.negSucc 643, Int.ofNat 841,
    Int.ofNat 748, Int.negSucc 4233, Int.ofNat 475, Int.ofNat 2322, Int.negSucc 476, Int.negSucc 613, Int.ofNat 159, Int.ofNat 98,
    Int.negSucc 30, Int.negSucc 10, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c4_snd_p2 : List (List Int) := [
  [
    Int.ofNat 188, Int.negSucc 876, Int.ofNat 416, Int.negSucc 1264, Int.ofNat 463, Int.negSucc 1542, Int.ofNat 284, Int.negSucc 416,
    Int.negSucc 212, Int.ofNat 1859, Int.negSucc 258, Int.negSucc 1010, Int.ofNat 213, Int.ofNat 266, Int.negSucc 68, Int.negSucc 42,
    Int.ofNat 12, Int.ofNat 4, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 28, Int.negSucc 103, Int.ofNat 60, Int.negSucc 143, Int.ofNat 61, Int.negSucc 167, Int.ofNat 28, Int.negSucc 38,
    Int.negSucc 38, Int.ofNat 203, Int.negSucc 19, Int.negSucc 112, Int.ofNat 21, Int.ofNat 29, Int.negSucc 7, Int.negSucc 4,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 7, Int.ofNat 35, Int.negSucc 17, Int.ofNat 50, Int.negSucc 18, Int.ofNat 62, Int.negSucc 11, Int.ofNat 16,
    Int.ofNat 9, Int.negSucc 74, Int.ofNat 9, Int.ofNat 40, Int.negSucc 8, Int.negSucc 10, Int.ofNat 2, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1, Int.ofNat 3, Int.negSucc 2, Int.ofNat 5, Int.negSucc 2, Int.ofNat 6, Int.negSucc 0, Int.ofNat 1,
    Int.ofNat 1, Int.negSucc 7, Int.ofNat 0, Int.ofNat 4, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c4_snd_p3 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c4_snd_p4 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c4_snd_p5 : List (List Int) := [
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c4_snd_p6 : List (List Int) := [
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def cd_LL_l3a_c4_snd_M : List (List Int) := cd_LL_l3a_c4_snd_p0 ++ cd_LL_l3a_c4_snd_p1 ++ cd_LL_l3a_c4_snd_p2 ++ cd_LL_l3a_c4_snd_p3 ++ cd_LL_l3a_c4_snd_p4 ++ cd_LL_l3a_c4_snd_p5 ++ cd_LL_l3a_c4_snd_p6
def cd_LL_l3a_c4_snd : List (List Int) × Nat := (cd_LL_l3a_c4_snd_M, 740985587)

def cd_LL_l3a_c4 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LL_l3a_c4_fst, cd_LL_l3a_c4_snd)
theorem cert_cd_LL_l3a_c4 :
    bTube2DPairEq (fBuildCdChunk true false 16 4 raw_sep_bL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      cd_LL_l3a_c4 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

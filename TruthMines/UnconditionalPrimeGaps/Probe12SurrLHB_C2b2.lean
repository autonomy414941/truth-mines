import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHB_C2b1

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHB_ccc6_p0 : List (List Int) := [
  [
    Int.negSucc 2992143634676, Int.ofNat 4615719006003, Int.negSucc 1455084234312, Int.negSucc 1467953417845, Int.ofNat 2662039809883, Int.negSucc 2106270620652, Int.ofNat 839681714909, Int.ofNat 111041973218,
    Int.negSucc 400993235696, Int.ofNat 265230387534, Int.negSucc 57821090759, Int.negSucc 47025140004, Int.ofNat 55908535097, Int.negSucc 31426130594, Int.ofNat 11600755557, Int.negSucc 2982132743,
    Int.ofNat 543570086, Int.negSucc 74925438, Int.ofNat 9814210, Int.negSucc 1205779, Int.negSucc 423444, Int.ofNat 592027, Int.negSucc 202505, Int.ofNat 61245,
    Int.negSucc 120127, Int.ofNat 10921, Int.ofNat 17617, Int.negSucc 156369, Int.ofNat 140724, Int.negSucc 103831, Int.ofNat 7976, Int.ofNat 239136,
    Int.negSucc 123696, Int.negSucc 12444, Int.ofNat 156300, Int.negSucc 224698, Int.negSucc 160170, Int.ofNat 240960, Int.ofNat 125530, Int.negSucc 137609,
    Int.negSucc 84153, Int.ofNat 45791, Int.ofNat 45401, Int.negSucc 11085, Int.negSucc 19106, Int.ofNat 1979, Int.ofNat 4420, Int.ofNat 3154,
    Int.ofNat 3872, Int.negSucc 520, Int.negSucc 1770, Int.negSucc 437, Int.negSucc 347, Int.negSucc 102, Int.negSucc 113, Int.negSucc 329,
    Int.negSucc 178, Int.negSucc 20, Int.ofNat 51, Int.ofNat 75, Int.ofNat 52, Int.ofNat 28, Int.ofNat 13, Int.ofNat 4,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3013747131897, Int.ofNat 5868203405791, Int.negSucc 5316473144635, Int.ofNat 4272274257066, Int.negSucc 2831075829863, Int.ofNat 1341514522341, Int.negSucc 213251751280, Int.negSucc 344937498124,
    Int.ofNat 418437879560, Int.negSucc 259615966861, Int.ofNat 90600027169, Int.negSucc 2497632434, Int.negSucc 17452095162, Int.ofNat 11037646215, Int.negSucc 3601964678, Int.ofNat 615946380,
    Int.negSucc 26744582, Int.negSucc 737174, Int.negSucc 7004658, Int.ofNat 2190225, Int.ofNat 3527397, Int.negSucc 2514519, Int.negSucc 888113, Int.ofNat 1623545,
    Int.negSucc 530280, Int.negSucc 399034, Int.ofNat 327705, Int.negSucc 260918, Int.ofNat 109342, Int.negSucc 168725, Int.ofNat 94952, Int.ofNat 430365,
    Int.negSucc 268112, Int.ofNat 10561, Int.ofNat 302982, Int.negSucc 469904, Int.negSucc 303478, Int.ofNat 491605, Int.ofNat 239259, Int.negSucc 279246,
    Int.negSucc 162955, Int.ofNat 93210, Int.ofNat 89144, Int.negSucc 22833, Int.negSucc 37881, Int.ofNat 4238, Int.ofNat 8834, Int.ofNat 6279,
    Int.ofNat 7675, Int.negSucc 1053, Int.negSucc 3520, Int.negSucc 917, Int.negSucc 662, Int.negSucc 193, Int.negSucc 249, Int.negSucc 649,
    Int.negSucc 353, Int.negSucc 42, Int.ofNat 106, Int.ofNat 150, Int.ofNat 103, Int.ofNat 57, Int.ofNat 25, Int.ofNat 9,
    Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5310983622610, Int.negSucc 8138634915360, Int.ofNat 2309107181070, Int.ofNat 3303384698076, Int.negSucc 5884334482139, Int.ofNat 5089542877754, Int.negSucc 2601429290754, Int.ofNat 388512545756,
    Int.ofNat 625751842830, Int.negSucc 648454468831, Int.ofNat 311404795851, Int.negSucc 48904130450, Int.negSucc 43108826342, Int.ofNat 39687603087, Int.negSucc 17698344162, Int.ofNat 5026959859,
    Int.negSucc 954725163, Int.ofNat 135320108, Int.negSucc 25693076, Int.ofNat 6796229, Int.ofNat 3256672, Int.negSucc 3891981, Int.negSucc 290350, Int.ofNat 1931908,
    Int.negSucc 837355, Int.negSucc 393329, Int.ofNat 428964, Int.negSucc 301218, Int.ofNat 81058, Int.negSucc 140162, Int.ofNat 114542, Int.ofNat 406037,
    Int.negSucc 273989, Int.ofNat 29384, Int.ofNat 287291, Int.negSucc 483715, Int.negSucc 279901, Int.ofNat 501804, Int.ofNat 222280, Int.negSucc 286246,
    Int.negSucc 155268, Int.ofNat 97462, Int.ofNat 86840, Int.negSucc 24920, Int.negSucc 37364, Int.ofNat 4986, Int.ofNat 8863, Int.ofNat 6263,
    Int.ofNat 7546, Int.negSucc 1210, Int.negSucc 3515, Int.negSucc 888, Int.negSucc 642, Int.negSucc 188, Int.negSucc 259, Int.negSucc 647,
    Int.negSucc 346, Int.negSucc 36, Int.ofNat 109, Int.ofNat 150, Int.ofNat 102, Int.ofNat 56, Int.ofNat 24, Int.ofNat 9,
    Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7756003749938, Int.negSucc 14948089950092, Int.ofNat 13095461315242, Int.negSucc 9843461706225, Int.ofNat 5736390349796, Int.negSucc 1951550057571, Int.negSucc 446003578920, Int.ofNat 1209810564721,
    Int.negSucc 906707847756, Int.ofNat 329644906619, Int.ofNat 40811946670, Int.negSucc 138374536130, Int.ofNat 98071959920, Int.negSucc 41725602039, Int.ofNat 11412475122, Int.negSucc 1773879150,
    Int.ofNat 50897913, Int.ofNat 33649454, Int.negSucc 5933619, Int.ofNat 1224712, Int.negSucc 610622, Int.ofNat 361776, Int.negSucc 273436, Int.ofNat 361814,
    Int.negSucc 372155, Int.negSucc 1977, Int.ofNat 66760, Int.negSucc 287161, Int.ofNat 258359, Int.negSucc 221364, Int.ofNat 80890, Int.ofNat 450197,
    Int.negSucc 285908, Int.ofNat 18459, Int.ofNat 283071, Int.negSucc 490649, Int.negSucc 259326, Int.ofNat 515233, Int.ofNat 203777, Int.negSucc 298198,
    Int.negSucc 146102, Int.ofNat 105260, Int.ofNat 83907, Int.negSucc 28722, Int.negSucc 36598, Int.ofNat 6245, Int.ofNat 8948, Int.ofNat 6236,
    Int.ofNat 7335, Int.negSucc 1504, Int.negSucc 3508, Int.negSucc 784, Int.negSucc 650, Int.negSucc 181, Int.negSucc 256, Int.negSucc 658,
    Int.negSucc 331, Int.negSucc 24, Int.ofNat 111, Int.ofNat 150, Int.ofNat 100, Int.ofNat 54, Int.ofNat 24, Int.ofNat 8,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1757566753523, Int.ofNat 1683216421216, Int.ofNat 2480651917559, Int.negSucc 6109781891156, Int.ofNat 7095415249790, Int.negSucc 5442762693876, Int.ofNat 2733689484737, Int.negSucc 590056392703,
    Int.negSucc 361934272902, Int.ofNat 427081838430, Int.negSucc 186503834844, Int.ofNat 2602535489, Int.ofNat 52474561274, Int.negSucc 39617212444, Int.ofNat 17192662806, Int.negSucc 4916609081,
    Int.ofNat 901394414, Int.negSucc 87670593, Int.negSucc 442965, Int.ofNat 346544, Int.ofNat 1964808, Int.negSucc 761961, Int.negSucc 902176, Int.ofNat 973496,
    Int.negSucc 375375, Int.negSucc 184548, Int.ofNat 132373, Int.negSucc 225971, Int.ofNat 196557, Int.negSucc 228800, Int.ofNat 151212, Int.ofNat 415651,
    Int.negSucc 317961, Int.ofNat 58863, Int.ofNat 255494, Int.negSucc 521898, Int.negSucc 206777, Int.ofNat 537617, Int.ofNat 163498, Int.negSucc 313453,
    Int.negSucc 126887, Int.ofNat 114737, Int.ofNat 77636, Int.negSucc 33462, Int.negSucc 35003, Int.ofNat 7972, Int.ofNat 8937, Int.ofNat 6164,
    Int.ofNat 7007, Int.negSucc 1853, Int.negSucc 3463, Int.negSucc 718, Int.negSucc 615, Int.negSucc 164, Int.negSucc 282, Int.negSucc 654,
    Int.negSucc 311, Int.negSucc 12, Int.ofNat 117, Int.ofNat 150, Int.ofNat 97, Int.ofNat 52, Int.ofNat 22, Int.ofNat 8,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8983834031719, Int.ofNat 17167433893087, Int.negSucc 14711999424372, Int.ofNat 10724881682764, Int.negSucc 5955472227534, Int.ofNat 1683898051234, Int.ofNat 991758263970, Int.negSucc 1823261215460,
    Int.ofNat 1416332543059, Int.negSucc 652035690396, Int.ofNat 109096360396, Int.ofNat 92602040478, Int.negSucc 92326161912, Int.ofNat 43092874165, Int.negSucc 11619064700, Int.ofNat 1336974350,
    Int.ofNat 184002438, Int.negSucc 67459155, Int.negSucc 8922836, Int.ofNat 6250662, Int.ofNat 4712786, Int.negSucc 4592840, Int.negSucc 631149, Int.ofNat 2251283,
    Int.negSucc 860865, Int.negSucc 446492, Int.ofNat 393339, Int.negSucc 196962, Int.ofNat 56253, Int.negSucc 192784, Int.ofNat 255321, Int.ofNat 342137,
    Int.negSucc 354103, Int.ofNat 122154, Int.ofNat 210799, Int.negSucc 561161, Int.negSucc 131558, Int.ofNat 561548, Int.ofNat 106874, Int.negSucc 329362,
    Int.negSucc 99610, Int.ofNat 125216, Int.ofNat 68403, Int.negSucc 39009, Int.negSucc 32526, Int.ofNat 10089, Int.ofNat 8828, Int.ofNat 6041,
    Int.ofNat 6555, Int.negSucc 2253, Int.negSucc 3382, Int.negSucc 657, Int.negSucc 557, Int.negSucc 144, Int.negSucc 324, Int.negSucc 642,
    Int.negSucc 285, Int.negSucc 0, Int.ofNat 126, Int.ofNat 148, Int.ofNat 93, Int.ofNat 49, Int.ofNat 20, Int.ofNat 7,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1027158023283, Int.ofNat 3383194166159, Int.negSucc 6374007056772, Int.ofNat 8830538058023, Int.negSucc 9032737388181, Int.ofNat 6879044084673, Int.negSucc 3672108045257, Int.ofNat 964358242048,
    Int.ofNat 453950346551, Int.negSucc 733194441173, Int.ofNat 473100728653, Int.negSucc 171575664054, Int.ofNat 15587553959, Int.ofNat 21389570741, Int.negSucc 14190133556, Int.ofNat 4497647108,
    Int.negSucc 711039543, Int.ofNat 10557437, Int.ofNat 6784806, Int.ofNat 6161336, Int.negSucc 1335775, Int.negSucc 2300639, Int.ofNat 966225, Int.ofNat 886142,
    Int.negSucc 994938, Int.ofNat 82802, Int.ofNat 177259, Int.negSucc 279669, Int.ofNat 202249, Int.negSucc 206259, Int.ofNat 240613, Int.ofNat 324486,
    Int.negSucc 356575, Int.ofNat 141336, Int.ofNat 160060, Int.negSucc 569548, Int.negSucc 54052, Int.ofNat 569294, Int.ofNat 47370, Int.negSucc 339748,
    Int.negSucc 70022, Int.ofNat 135161, Int.ofNat 57790, Int.negSucc 45070, Int.negSucc 29316, Int.ofNat 12453, Int.ofNat 8589, Int.ofNat 5904,
    Int.ofNat 6045, Int.negSucc 2784, Int.negSucc 3292, Int.negSucc 483, Int.negSucc 542, Int.negSucc 142, Int.negSucc 339, Int.negSucc 643,
    Int.negSucc 255, Int.ofNat 21, Int.ofNat 131, Int.ofNat 146, Int.ofNat 89, Int.ofNat 46, Int.ofNat 19, Int.ofNat 6,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9131949918800, Int.negSucc 17442023264195, Int.ofNat 14801732016571, Int.negSucc 10308179138934, Int.ofNat 4838299480004, Int.negSucc 77122936324, Int.negSucc 2556755965000, Int.ofNat 2872473372491,
    Int.negSucc 1826206649749, Int.ofNat 622115070389, Int.ofNat 73561077548, Int.negSucc 245197618623, Int.ofNat 168694848400, Int.negSucc 67676594622, Int.ofNat 15812608572, Int.negSucc 1135437203,
    Int.negSucc 449204724, Int.ofNat 100929123, Int.ofNat 13855512, Int.negSucc 6818972, Int.negSucc 1001681, Int.ofNat 1802663, Int.negSucc 553128, Int.negSucc 131642,
    Int.negSucc 189564, Int.ofNat 172228, Int.negSucc 171634, Int.negSucc 105800, Int.ofNat 274550, Int.negSucc 311750, Int.ofNat 303541, Int.ofNat 309666,
    Int.negSucc 394740, Int.ofNat 175144, Int.ofNat 110362, Int.negSucc 582773, Int.ofNat 37572, Int.ofNat 574870, Int.negSucc 26040, Int.negSucc 347873,
    Int.negSucc 32069, Int.ofNat 144593, Int.ofNat 43410, Int.negSucc 51311, Int.negSucc 24773, Int.ofNat 15030, Int.ofNat 8136, Int.ofNat 5698,
    Int.ofNat 5370, Int.negSucc 3335, Int.negSucc 3103, Int.negSucc 333, Int.negSucc 524, Int.negSucc 123, Int.negSucc 373, Int.negSucc 637,
    Int.negSucc 214, Int.ofNat 42, Int.ofNat 138, Int.ofNat 144, Int.ofNat 84, Int.ofNat 42, Int.ofNat 17, Int.ofNat 5,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p1 : List (List Int) := [
  [
    Int.ofNat 2334301026120, Int.negSucc 5574592689935, Int.ofNat 7541955286382, Int.negSucc 8930127129839, Int.ofNat 8497102410514, Int.negSucc 6261489472199, Int.ofNat 3310796782480, Int.negSucc 891610984432,
    Int.negSucc 378262566184, Int.ofNat 644681568397, Int.negSucc 424167797503, Int.ofNat 154320090908, Int.negSucc 10468006802, Int.negSucc 23522707355, Int.ofNat 14898400466, Int.negSucc 4258428828,
    Int.ofNat 318412376, Int.ofNat 173849740, Int.negSucc 51541059, Int.negSucc 1188752, Int.ofNat 8959621, Int.negSucc 4646330, Int.negSucc 1621419, Int.ofNat 2509240,
    Int.negSucc 665155, Int.negSucc 517464, Int.ofNat 264925, Int.ofNat 23761, Int.negSucc 15193, Int.negSucc 231466, Int.ofNat 478998, Int.ofNat 150391,
    Int.negSucc 424453, Int.ofNat 272611, Int.ofNat 14161, Int.negSucc 600894, Int.ofNat 172007, Int.ofNat 564982, Int.negSucc 125804, Int.negSucc 343323,
    Int.ofNat 18582, Int.ofNat 148466, Int.ofNat 23947, Int.negSucc 55998, Int.negSucc 18503, Int.ofNat 17465, Int.ofNat 7294, Int.ofNat 5414,
    Int.ofNat 4582, Int.negSucc 3837, Int.negSucc 2851, Int.negSucc 231, Int.negSucc 457, Int.negSucc 114, Int.negSucc 435, Int.negSucc 605,
    Int.negSucc 171, Int.ofNat 59, Int.ofNat 147, Int.ofNat 139, Int.ofNat 77, Int.ofNat 39, Int.ofNat 14, Int.ofNat 5,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7100894046397, Int.ofNat 13635843174187, Int.negSucc 11755854786907, Int.ofNat 8411457959542, Int.negSucc 4149111238707, Int.ofNat 236545240444, Int.ofNat 2118353789639, Int.negSucc 2589652073295,
    Int.ofNat 1815251656569, Int.negSucc 767454067806, Int.ofNat 79162448159, Int.ofNat 151833553506, Int.negSucc 127993904127, Int.ofNat 53064401929, Int.negSucc 10664229350, Int.negSucc 541847586,
    Int.ofNat 715765249, Int.ofNat 4249952, Int.negSucc 91824223, Int.ofNat 28807313, Int.ofNat 282502, Int.negSucc 6102246, Int.ofNat 2334442, Int.ofNat 1431433,
    Int.negSucc 1602560, Int.ofNat 156900, Int.ofNat 247054, Int.negSucc 145110, Int.ofNat 70163, Int.negSucc 156481, Int.ofNat 461861, Int.ofNat 50860,
    Int.negSucc 383404, Int.ofNat 301071, Int.negSucc 91213, Int.negSucc 557493, Int.ofNat 297941, Int.ofNat 514398, Int.negSucc 219467, Int.negSucc 318979,
    Int.ofNat 68022, Int.ofNat 145375, Int.ofNat 3561, Int.negSucc 58809, Int.negSucc 11250, Int.ofNat 19451, Int.ofNat 6195, Int.ofNat 5146,
    Int.ofNat 3689, Int.negSucc 4372, Int.negSucc 2530, Int.negSucc 52, Int.negSucc 441, Int.negSucc 123, Int.negSucc 472, Int.negSucc 579,
    Int.negSucc 122, Int.ofNat 82, Int.ofNat 152, Int.ofNat 133, Int.ofNat 71, Int.ofNat 34, Int.ofNat 12, Int.ofNat 4,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1456112887687, Int.ofNat 3550403890843, Int.negSucc 5061925606966, Int.ofNat 6462185111256, Int.negSucc 6763420230809, Int.ofNat 5595739229215, Int.negSucc 3437948019943, Int.ofNat 1254894213390,
    Int.ofNat 169647092622, Int.negSucc 656701628097, Int.ofNat 537394220176, Int.negSucc 255203196844, Int.ofNat 63978599628, Int.ofNat 3262676274, Int.negSucc 8322192942, Int.ofNat 1922489256,
    Int.ofNat 483453631, Int.negSucc 300640271, Int.negSucc 3182605, Int.ofNat 36914894, Int.negSucc 12613180, Int.ofNat 2040760, Int.ofNat 1137666, Int.negSucc 1072761,
    Int.negSucc 331528, Int.ofNat 531647, Int.negSucc 318154, Int.ofNat 47838, Int.ofNat 181820, Int.negSucc 241376, Int.ofNat 486812, Int.negSucc 9074,
    Int.negSucc 365123, Int.ofNat 311809, Int.negSucc 183082, Int.negSucc 487541, Int.ofNat 415502, Int.ofNat 437304, Int.negSucc 310569, Int.negSucc 277841,
    Int.ofNat 118678, Int.ofNat 134880, Int.negSucc 18858, Int.negSucc 59057, Int.negSucc 2712, Int.ofNat 20800, Int.ofNat 4744, Int.ofNat 4835,
    Int.ofNat 2700, Int.negSucc 4847, Int.negSucc 2116, Int.ofNat 130, Int.negSucc 453, Int.negSucc 136, Int.negSucc 503, Int.negSucc 547,
    Int.negSucc 67, Int.ofNat 105, Int.ofNat 154, Int.ofNat 126, Int.ofNat 63, Int.ofNat 29, Int.ofNat 10, Int.ofNat 3,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5472485457420, Int.negSucc 10594173231742, Int.ofNat 9278326780456, Int.negSucc 6659562387305, Int.ofNat 3102455944246, Int.ofNat 234764086632, Int.negSucc 2188165935936, Int.ofNat 2439040371322,
    Int.negSucc 1602632111115, Int.ofNat 596651100146, Int.ofNat 14623303585, Int.negSucc 184165095399, Int.ofNat 130643516845, Int.negSucc 48943641115, Int.ofNat 8381719201, Int.ofNat 658613328,
    Int.negSucc 223646112, Int.negSucc 282596028, Int.ofNat 121772966, Int.ofNat 6811791, Int.negSucc 12312370, Int.ofNat 2559821, Int.negSucc 2146390, Int.ofNat 1190069,
    Int.ofNat 20727, Int.negSucc 312351, Int.negSucc 91690, Int.ofNat 313111, Int.negSucc 86262, Int.negSucc 171492, Int.ofNat 607625, Int.negSucc 187709,
    Int.negSucc 331686, Int.ofNat 358157, Int.negSucc 296989, Int.negSucc 398382, Int.ofNat 540415, Int.ofNat 327188, Int.negSucc 402575, Int.negSucc 213065,
    Int.ofNat 170372, Int.ofNat 112919, Int.negSucc 42795, Int.negSucc 54980, Int.ofNat 6834, Int.ofNat 21017, Int.ofNat 2968, Int.ofNat 4543,
    Int.ofNat 1559, Int.negSucc 5159, Int.negSucc 1569, Int.ofNat 205, Int.negSucc 439, Int.negSucc 141, Int.negSucc 562, Int.negSucc 487,
    Int.negSucc 9, Int.ofNat 120, Int.ofNat 157, Int.ofNat 116, Int.ofNat 55, Int.ofNat 26, Int.ofNat 8, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 799654393154, Int.negSucc 2021809239605, Int.ofNat 3057007860592, Int.negSucc 4104591093940, Int.ofNat 4492113184022, Int.negSucc 3879356407968, Int.ofNat 2496984493628, Int.negSucc 984470901279,
    Int.negSucc 64089484291, Int.ofNat 456460893999, Int.negSucc 392632063691, Int.ofNat 191353719749, Int.negSucc 49723092929, Int.negSucc 467822767, Int.ofNat 4239065981, Int.negSucc 139948953,
    Int.negSucc 710488455, Int.ofNat 96463358, Int.ofNat 126308085, Int.negSucc 43819335, Int.negSucc 3721978, Int.ofNat 1299373, Int.negSucc 877293, Int.ofNat 2703610,
    Int.negSucc 1407677, Int.negSucc 347676, Int.ofNat 408566, Int.ofNat 210308, Int.negSucc 295911, Int.ofNat 43498, Int.ofNat 614509, Int.negSucc 395052,
    Int.negSucc 224041, Int.ofNat 369281, Int.negSucc 419243, Int.negSucc 253241, Int.ofNat 640565, Int.ofNat 169929, Int.negSucc 471424, Int.negSucc 120102,
    Int.ofNat 211209, Int.ofNat 77953, Int.negSucc 63997, Int.negSucc 45901, Int.ofNat 16336, Int.ofNat 19763, Int.ofNat 1020, Int.ofNat 4271,
    Int.ofNat 387, Int.negSucc 5291, Int.negSucc 1004, Int.ofNat 267, Int.negSucc 426, Int.negSucc 181, Int.negSucc 603, Int.negSucc 409,
    Int.ofNat 43, Int.ofNat 134, Int.ofNat 157, Int.ofNat 105, Int.ofNat 47, Int.ofNat 22, Int.ofNat 6, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3594354086395, Int.ofNat 7034613715097, Int.negSucc 6377058196483, Int.ofNat 4911484762182, Int.negSucc 2737829795197, Int.ofNat 502412022322, Int.ofNat 1018850534101, Int.negSucc 1479335839941,
    Int.ofNat 1133950054314, Int.negSucc 533708646886, Int.ofNat 98516766134, Int.ofNat 66157390560, Int.negSucc 65025859941, Int.ofNat 25387017323, Int.negSucc 3656958786, Int.negSucc 383784281,
    Int.negSucc 299340568, Int.ofNat 336392134, Int.negSucc 4786074, Int.negSucc 68958676, Int.ofNat 13527341, Int.ofNat 5425241, Int.negSucc 173816, Int.negSucc 308496,
    Int.negSucc 1514132, Int.ofNat 948304, Int.negSucc 34162, Int.negSucc 26425, Int.negSucc 33669, Int.ofNat 149029, Int.ofNat 389514, Int.negSucc 462938,
    Int.negSucc 50708, Int.ofNat 263774, Int.negSucc 493652, Int.negSucc 30140, Int.ofNat 661063, Int.negSucc 31651, Int.negSucc 482946, Int.negSucc 4872,
    Int.ofNat 225564, Int.ofNat 32830, Int.negSucc 76955, Int.negSucc 32361, Int.ofNat 24244, Int.ofNat 16862, Int.negSucc 776, Int.ofNat 4149,
    Int.negSucc 833, Int.negSucc 5320, Int.negSucc 362, Int.ofNat 354, Int.negSucc 500, Int.negSucc 223, Int.negSucc 597, Int.negSucc 340,
    Int.ofNat 97, Int.ofNat 148, Int.ofNat 150, Int.ofNat 93, Int.ofNat 39, Int.ofNat 17, Int.ofNat 4, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 296302363577, Int.negSucc 298331714343, Int.negSucc 546019275986, Int.ofNat 1720793388248, Int.negSucc 2731113351670, Int.ofNat 3031447409232, Int.negSucc 2448392005490, Int.ofNat 1346015443256,
    Int.negSucc 327725571091, Int.negSucc 220323957990, Int.ofNat 312438885454, Int.negSucc 192081965890, Int.ofNat 69613182622, Int.negSucc 13522103514, Int.ofNat 1403984908, Int.negSucc 974291600,
    Int.ofNat 427683925, Int.ofNat 183604172, Int.negSucc 146689033, Int.negSucc 31475624, Int.ofNat 44882627, Int.negSucc 2501476, Int.negSucc 7019727, Int.ofNat 614441,
    Int.ofNat 777668, Int.ofNat 349109, Int.negSucc 582074, Int.ofNat 493034, Int.negSucc 122911, Int.ofNat 43756, Int.ofNat 378384, Int.negSucc 495279,
    Int.ofNat 19235, Int.ofNat 177676, Int.negSucc 488304, Int.ofNat 164996, Int.ofNat 613848, Int.negSucc 218741, Int.negSucc 450541, Int.ofNat 108626,
    Int.ofNat 219656, Int.negSucc 15523, Int.negSucc 83121, Int.negSucc 15670, Int.ofNat 30349, Int.ofNat 12670, Int.negSucc 2278, Int.ofNat 3942,
    Int.negSucc 2139, Int.negSucc 4984, Int.ofNat 335, Int.ofNat 248, Int.negSucc 532, Int.negSucc 242, Int.negSucc 615, Int.negSucc 242,
    Int.ofNat 149, Int.ofNat 150, Int.ofNat 143, Int.ofNat 80, Int.ofNat 31, Int.ofNat 14, Int.ofNat 3, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2377285763454, Int.negSucc 4731941316660, Int.ofNat 4497856274817, Int.negSucc 3743960853932, Int.ofNat 2399097359437, Int.negSucc 813036689036, Int.negSucc 449579735223, Int.ofNat 1014549497286,
    Int.negSucc 928536242322, Int.ofNat 538241236201, Int.negSucc 186003398277, Int.ofNat 11832969957, Int.ofNat 24558594938, Int.negSucc 12527690220, Int.ofNat 2152603348, Int.negSucc 250679756,
    Int.ofNat 450124531, Int.negSucc 106820426, Int.negSucc 168148059, Int.ofNat 77479519, Int.ofNat 41527988, Int.negSucc 36745575, Int.negSucc 567443, Int.ofNat 8142128,
    Int.negSucc 1722009, Int.negSucc 1076694, Int.ofNat 563943, Int.ofNat 481173, Int.negSucc 635787, Int.ofNat 410177, Int.ofNat 320668, Int.negSucc 695732,
    Int.ofNat 180561, Int.ofNat 113720, Int.negSucc 490077, Int.ofNat 366405, Int.ofNat 519075, Int.negSucc 412036, Int.negSucc 369442, Int.ofNat 227664,
    Int.ofNat 185830, Int.negSucc 68980, Int.negSucc 78035, Int.ofNat 4613, Int.ofNat 33075, Int.ofNat 6925, Int.negSucc 3272, Int.ofNat 3808,
    Int.negSucc 3340, Int.negSucc 4385, Int.ofNat 943, Int.ofNat 77, Int.negSucc 538, Int.negSucc 288, Int.negSucc 605, Int.negSucc 124,
    Int.ofNat 184, Int.ofNat 147, Int.ofNat 135, Int.ofNat 65, Int.ofNat 24, Int.ofNat 11, Int.ofNat 1, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p2 : List (List Int) := [
  [
    Int.negSucc 861680089168, Int.ofNat 1516779449517, Int.negSucc 855311998077, Int.negSucc 218514502730, Int.ofNat 1347907673696, Int.negSucc 1989193808840, Int.ofNat 1844511075990, Int.negSucc 1120377853252,
    Int.ofNat 325735593103, Int.ofNat 150770997442, Int.negSucc 258518717104, Int.ofNat 173152956545, Int.negSucc 70865341434, Int.ofNat 18351863065, Int.negSucc 3444563354, Int.ofNat 871932609,
    Int.negSucc 3828963, Int.negSucc 252855118, Int.ofNat 5855905, Int.ofNat 137551121, Int.negSucc 49944877, Int.negSucc 34748155, Int.ofNat 28123078, Int.negSucc 48593,
    Int.negSucc 6399314, Int.ofNat 1966509, Int.ofNat 650496, Int.negSucc 354537, Int.negSucc 203092, Int.ofNat 618118, Int.negSucc 182179, Int.negSucc 589612,
    Int.ofNat 403273, Int.negSucc 112012, Int.negSucc 377179, Int.ofNat 583928, Int.ofNat 288571, Int.negSucc 569503, Int.negSucc 197185, Int.ofNat 317887,
    Int.ofNat 107868, Int.negSucc 111055, Int.negSucc 56215, Int.ofNat 22992, Int.ofNat 30571, Int.ofNat 837, Int.negSucc 3154, Int.ofNat 3552,
    Int.negSucc 4481, Int.negSucc 3542, Int.ofNat 1457, Int.negSucc 112, Int.negSucc 590, Int.negSucc 329, Int.negSucc 539, Int.negSucc 21,
    Int.ofNat 208, Int.ofNat 145, Int.ofNat 120, Int.ofNat 51, Int.ofNat 19, Int.ofNat 7, Int.ofNat 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1370415795003, Int.ofNat 2768760570504, Int.negSucc 2753052224874, Int.ofNat 2489343896510, Int.negSucc 1869707947432, Int.ofNat 1014150520643, Int.negSucc 211523924811, Int.negSucc 281119366838,
    Int.ofNat 403862657279, Int.negSucc 290242784175, Int.ofNat 127677703414, Int.negSucc 26410589104, Int.negSucc 5317415107, Int.ofNat 5088631200, Int.negSucc 1235777484, Int.ofNat 332570580,
    Int.negSucc 197910905, Int.negSucc 138898375, Int.ofNat 198178769, Int.ofNat 7900505, Int.negSucc 103513987, Int.ofNat 36810874, Int.ofNat 23915894, Int.negSucc 20388072,
    Int.ofNat 963837, Int.ofNat 4302472, Int.negSucc 1533764, Int.negSucc 12117, Int.ofNat 166490, Int.ofNat 295231, Int.negSucc 378433, Int.negSucc 311988,
    Int.ofNat 406407, Int.negSucc 290725, Int.negSucc 139196, Int.ofNat 666859, Int.negSucc 9695, Int.negSucc 611358, Int.ofNat 12001, Int.ofNat 345719,
    Int.ofNat 11159, Int.negSucc 130263, Int.negSucc 25590, Int.ofNat 36036, Int.ofNat 24345, Int.negSucc 4552, Int.negSucc 2268, Int.ofNat 2993,
    Int.negSucc 5381, Int.negSucc 2433, Int.ofNat 1819, Int.negSucc 401, Int.negSucc 621, Int.negSucc 338, Int.negSucc 456, Int.ofNat 76,
    Int.ofNat 221, Int.ofNat 135, Int.ofNat 102, Int.ofNat 39, Int.ofNat 14, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 853430698693, Int.negSucc 1613478741991, Int.ofNat 1277114385533, Int.negSucc 638738938126, Int.negSucc 178829233832, Int.ofNat 863975329929, Int.negSucc 1133572277152, Int.ofNat 955062750082,
    Int.negSucc 547828562543, Int.ofNat 182916954248, Int.ofNat 6018278025, Int.negSucc 46753613341, Int.ofNat 28166720035, Int.negSucc 9022586231, Int.ofNat 1844285770, Int.negSucc 286946403,
    Int.negSucc 148932235, Int.ofNat 118300950, Int.ofNat 121402366, Int.negSucc 145475583, Int.negSucc 1749449, Int.ofNat 67165043, Int.negSucc 25148352, Int.negSucc 13948838,
    Int.ofNat 12838845, Int.negSucc 1118248, Int.negSucc 2039265, Int.ofNat 1056080, Int.negSucc 301440, Int.ofNat 289146, Int.negSucc 365117, Int.negSucc 220251,
    Int.ofNat 360941, Int.negSucc 329801, Int.ofNat 97648, Int.ofNat 602436, Int.negSucc 295812, Int.negSucc 536259, Int.ofNat 216724, Int.ofNat 308458,
    Int.negSucc 88022, Int.negSucc 123847, Int.ofNat 9543, Int.ofNat 42008, Int.ofNat 14877, Int.negSucc 8566, Int.negSucc 545, Int.ofNat 2048,
    Int.negSucc 6037, Int.negSucc 1030, Int.ofNat 1959, Int.negSucc 833, Int.negSucc 550, Int.negSucc 323, Int.negSucc 383, Int.ofNat 186,
    Int.ofNat 217, Int.ofNat 115, Int.ofNat 89, Int.ofNat 26, Int.ofNat 9, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 278891500402, Int.negSucc 649991549364, Int.ofNat 930033003088, Int.negSucc 1323084558376, Int.ofNat 1589617152498, Int.negSucc 1465884211320, Int.ofNat 926793495542, Int.negSucc 246948181214,
    Int.negSucc 233459281322, Int.ofNat 377372330792, Int.negSucc 288163548213, Int.ofNat 144828251029, Int.negSucc 50308645475, Int.ofNat 12246735865, Int.negSucc 2232975219, Int.ofNat 286637605,
    Int.negSucc 73366549, Int.ofNat 191652000, Int.negSucc 111201989, Int.negSucc 74808327, Int.ofNat 98056027, Int.negSucc 4111777, Int.negSucc 39862693, Int.ofNat 15940166,
    Int.ofNat 7824679, Int.negSucc 7392475, Int.ofNat 1112567, Int.ofNat 905127, Int.negSucc 636784, Int.ofNat 520465, Int.negSucc 638864, Int.negSucc 35065,
    Int.ofNat 378786, Int.negSucc 369757, Int.ofNat 301582, Int.ofNat 441851, Int.negSucc 537825, Int.negSucc 357118, Int.ofNat 390194, Int.ofNat 205502,
    Int.negSucc 175133, Int.negSucc 88377, Int.ofNat 43677, Int.ofNat 38284, Int.ofNat 3829, Int.negSucc 10190, Int.ofNat 1488, Int.ofNat 633,
    Int.negSucc 6057, Int.ofNat 401, Int.ofNat 1684, Int.negSucc 1128, Int.negSucc 448, Int.negSucc 343, Int.negSucc 242, Int.ofNat 265,
    Int.ofNat 187, Int.ofNat 104, Int.ofNat 71, Int.ofNat 15, Int.ofNat 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1070368872503, Int.ofNat 2075848149852, Int.negSucc 1778193136529, Int.ofNat 1108791742249, Int.negSucc 177796357082, Int.negSucc 636201450660, Int.ofNat 982902226613, Int.negSucc 825477608068,
    Int.ofNat 423731120439, Int.negSucc 79186965796, Int.negSucc 75862048499, Int.ofNat 84620797138, Int.negSucc 44859501039, Int.ofNat 14784429379, Int.negSucc 3143146985, Int.ofNat 399585746,
    Int.ofNat 70016631, Int.negSucc 11667263, Int.negSucc 130931574, Int.ofNat 91601896, Int.ofNat 32964280, Int.negSucc 58441349, Int.ofNat 5886263, Int.ofNat 21693620,
    Int.negSucc 8879696, Int.negSucc 4106804, Int.ofNat 4104018, Int.negSucc 847574, Int.negSucc 218944, Int.ofNat 404288, Int.negSucc 918769, Int.ofNat 423461,
    Int.ofNat 247296, Int.negSucc 412326, Int.ofNat 515795, Int.ofNat 175811, Int.negSucc 703083, Int.negSucc 74983, Int.ofNat 493110, Int.ofNat 39003,
    Int.negSucc 226818, Int.negSucc 23993, Int.ofNat 67296, Int.ofNat 24163, Int.negSucc 6168, Int.negSucc 9066, Int.ofNat 3464, Int.negSucc 1063,
    Int.negSucc 5609, Int.ofNat 1663, Int.ofNat 1228, Int.negSucc 1353, Int.negSucc 373, Int.negSucc 298, Int.negSucc 86, Int.ofNat 296,
    Int.ofNat 158, Int.ofNat 91, Int.ofNat 51, Int.ofNat 9, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 106933143402, Int.ofNat 269571178915, Int.negSucc 429060800317, Int.ofNat 643511126609, Int.negSucc 800847568003, Int.ofNat 783775016865, Int.negSucc 571766171400, Int.ofNat 270483598711,
    Int.negSucc 26391171621, Int.negSucc 84471150845, Int.ofNat 86435312868, Int.negSucc 47999320056, Int.ofNat 17068223312, Int.negSucc 3898147080, Int.ofNat 584248273, Int.negSucc 80111827,
    Int.ofNat 98483355, Int.negSucc 154590548, Int.ofNat 56651439, Int.ofNat 74355181, Int.negSucc 67650036, Int.negSucc 11439487, Int.ofNat 33294661, Int.negSucc 3469407,
    Int.negSucc 12118880, Int.ofNat 4379337, Int.ofNat 2919119, Int.negSucc 2386723, Int.ofNat 390884, Int.ofNat 1677, Int.negSucc 610721, Int.ofNat 709758,
    Int.negSucc 143308, Int.negSucc 192701, Int.ofNat 620274, Int.negSucc 256601, Int.negSucc 648464, Int.ofNat 285117, Int.ofNat 432826, Int.negSucc 159810,
    Int.negSucc 199586, Int.ofNat 53545, Int.ofNat 64730, Int.ofNat 3961, Int.negSucc 10665, Int.negSucc 5439, Int.ofNat 4291, Int.negSucc 3180,
    Int.negSucc 4462, Int.ofNat 2854, Int.ofNat 441, Int.negSucc 1573, Int.negSucc 146, Int.negSucc 238, Int.ofNat 20, Int.ofNat 324,
    Int.ofNat 119, Int.ofNat 72, Int.ofNat 37, Int.ofNat 3, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 378675357102, Int.negSucc 770249879463, Int.ofNat 798400365511, Int.negSucc 796631778797, Int.ofNat 689280843629, Int.negSucc 437376627174, Int.ofNat 106225272108, Int.ofNat 165133951901,
    Int.negSucc 276407745334, Int.ofNat 239047627311, Int.negSucc 140587316144, Int.ofNat 58685332354, Int.negSucc 17334353749, Int.ofNat 3731389594, Int.negSucc 756951980, Int.ofNat 249648613,
    Int.negSucc 116709196, Int.negSucc 18917481, Int.ofNat 111514437, Int.negSucc 60726683, Int.negSucc 33087187, Int.ofNat 40133449, Int.ofNat 4409234, Int.negSucc 16240608,
    Int.negSucc 486833, Int.ofNat 7291962, Int.negSucc 1056651, Int.negSucc 2823371, Int.ofNat 1252766, Int.negSucc 31376, Int.negSucc 338482, Int.ofNat 529306,
    Int.negSucc 287529, Int.ofNat 151204, Int.ofNat 387466, Int.negSucc 583923, Int.negSucc 323003, Int.ofNat 516269, Int.ofNat 215547, Int.negSucc 284938,
    Int.negSucc 103452, Int.ofNat 104271, Int.ofNat 39514, Int.negSucc 11053, Int.negSucc 9636, Int.negSucc 2147, Int.ofNat 3667, Int.negSucc 4674,
    Int.negSucc 2588, Int.ofNat 3390, Int.negSucc 593, Int.negSucc 1476, Int.ofNat 86, Int.negSucc 219, Int.ofNat 148, Int.ofNat 317,
    Int.ofNat 69, Int.ofNat 61, Int.ofNat 24, Int.negSucc 1, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 452755469804, Int.ofNat 850431484644, Int.negSucc 618042592697, Int.ofNat 134885088656, Int.ofNat 476601195480, Int.negSucc 917520892328, Int.ofNat 962973674370, Int.negSucc 659013943592,
    Int.ofNat 256270370562, Int.ofNat 18585413658, Int.negSucc 107597175493, Int.ofNat 84578384690, Int.negSucc 39251611078, Int.ofNat 12007633026, Int.negSucc 2506940411, Int.ofNat 446590086,
    Int.negSucc 165309232, Int.ofNat 117581023, Int.negSucc 23888615, Int.negSucc 59030042, Int.ofNat 42567929, Int.ofNat 11519767, Int.negSucc 17124845, Int.negSucc 4390095,
    Int.ofNat 6638119, Int.ofNat 4038256, Int.negSucc 5213588, Int.negSucc 1046676, Int.ofNat 2869230, Int.negSucc 932254, Int.negSucc 503168, Int.ofNat 696505,
    Int.negSucc 221270, Int.ofNat 194811, Int.ofNat 67229, Int.negSucc 621136, Int.ofNat 43931, Int.ofNat 549046, Int.negSucc 30711, Int.negSucc 312835,
    Int.ofNat 10890, Int.ofNat 121144, Int.ofNat 6154, Int.negSucc 19297, Int.negSucc 6146, Int.ofNat 626, Int.ofNat 2490, Int.negSucc 5524,
    Int.negSucc 534, Int.ofNat 3244, Int.negSucc 1569, Int.negSucc 1098, Int.ofNat 222, Int.negSucc 186, Int.ofNat 284, Int.ofNat 253,
    Int.ofNat 28, Int.ofNat 60, Int.ofNat 7, Int.negSucc 1, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p3 : List (List Int) := [
  [
    Int.negSucc 273652596883, Int.ofNat 578882330829, Int.negSucc 653098909176, Int.ofNat 703354720633, Int.negSucc 637365123401, Int.ofNat 412247381727, Int.negSucc 97258666233, Int.negSucc 164776718965,
    Int.ofNat 272120972953, Int.negSucc 234785187850, Int.ofNat 137892246851, Int.negSucc 57257148020, Int.ofNat 16548359660, Int.negSucc 3323752197, Int.ofNat 592294291, Int.negSucc 167341940,
    Int.ofNat 54332515, Int.ofNat 26201555, Int.negSucc 72279705, Int.ofNat 38549509, Int.ofNat 17382931, Int.negSucc 20964265, Int.negSucc 1320092, Int.ofNat 2881751,
    Int.ofNat 5792805, Int.negSucc 2095634, Int.negSucc 5810195, Int.ofNat 3967209, Int.ofNat 1641417, Int.negSucc 2860429, Int.ofNat 770859, Int.ofNat 863359,
    Int.negSucc 602632, Int.ofNat 262138, Int.negSucc 161008, Int.negSucc 537604, Int.ofNat 406055, Int.ofNat 435155, Int.negSucc 291068, Int.negSucc 245242,
    Int.ofNat 138264, Int.ofNat 97053, Int.negSucc 34897, Int.negSucc 16862, Int.ofNat 808, Int.ofNat 1836, Int.ofNat 202, Int.negSucc 5488,
    Int.ofNat 1566, Int.ofNat 2467, Int.negSucc 2304, Int.negSucc 617, Int.ofNat 327, Int.negSucc 106, Int.ofNat 338, Int.ofNat 176,
    Int.ofNat 11, Int.ofNat 48, Int.negSucc 2, Int.ofNat 0, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 441307741700, Int.negSucc 843589706673, Int.ofNat 678344467150, Int.negSucc 332151598951, Int.negSucc 114046763424, Int.ofNat 455082669204, Int.negSucc 532810786208, Int.ofNat 371267156091,
    Int.negSucc 133502416345, Int.negSucc 30415398533, Int.ofNat 79764077623, Int.negSucc 59978254857, Int.ofNat 27755735594, Int.negSucc 8586255761, Int.ofNat 1810147993, Int.negSucc 309458438,
    Int.ofNat 101084712, Int.negSucc 72459044, Int.ofNat 21726098, Int.ofNat 31226150, Int.negSucc 30017102, Int.ofNat 1926022, Int.ofNat 5114704, Int.ofNat 665852,
    Int.ofNat 2872581, Int.negSucc 7231776, Int.ofNat 818328, Int.ofNat 5603086, Int.negSucc 3497699, Int.negSucc 1476731, Int.ofNat 2675023, Int.negSucc 504441,
    Int.negSucc 695210, Int.ofNat 561846, Int.negSucc 511034, Int.negSucc 227927, Int.ofNat 699514, Int.ofNat 80952, Int.negSucc 460147, Int.negSucc 37591,
    Int.ofNat 214407, Int.ofNat 15290, Int.negSucc 58338, Int.ofNat 1954, Int.ofNat 4420, Int.negSucc 446, Int.negSucc 1545, Int.negSucc 4133,
    Int.ofNat 3124, Int.ofNat 1129, Int.negSucc 2699, Int.negSucc 10, Int.ofNat 408, Int.negSucc 74, Int.ofNat 346, Int.ofNat 114,
    Int.negSucc 6, Int.ofNat 38, Int.negSucc 6, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 62101062855, Int.negSucc 143034552324, Int.ofNat 205169241001, Int.negSucc 305141886360, Int.ofNat 396851731609, Int.negSucc 413626597730, Int.ofNat 327650720764, Int.negSucc 180321302087,
    Int.ofNat 46876710989, Int.ofNat 24557115019, Int.negSucc 37554048599, Int.ofNat 23910939553, Int.negSucc 9606758190, Int.ofNat 2616842098, Int.negSucc 556912300, Int.ofNat 152518572,
    Int.negSucc 60394559, Int.negSucc 1694765, Int.ofNat 45239886, Int.negSucc 36184257, Int.negSucc 1054470, Int.ofNat 15449667, Int.negSucc 7582027, Int.ofNat 3592240,
    Int.negSucc 2726532, Int.negSucc 4115656, Int.ofNat 6989849, Int.negSucc 876375, Int.negSucc 4555257, Int.ofNat 2965770, Int.ofNat 1311400, Int.negSucc 1980893,
    Int.ofNat 382926, Int.ofNat 373726, Int.negSucc 773306, Int.ofNat 373423, Int.ofNat 602162, Int.negSucc 376153, Int.negSucc 346930, Int.ofNat 198403,
    Int.ofNat 158864, Int.negSucc 72333, Int.negSucc 38664, Int.ofNat 20498, Int.negSucc 1171, Int.negSucc 2374, Int.negSucc 1525, Int.negSucc 2330,
    Int.ofNat 3778, Int.negSucc 598, Int.negSucc 2545, Int.ofNat 744, Int.ofNat 265, Int.negSucc 49, Int.ofNat 373, Int.ofNat 22,
    Int.negSucc 8, Int.ofNat 36, Int.negSucc 12, Int.ofNat 2, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 48842729633, Int.ofNat 120160893600, Int.negSucc 193678290913, Int.ofNat 299198426003, Int.negSucc 354885770360, Int.ofNat 274311826926, Int.negSucc 67909636850, Int.negSucc 148316261391,
    Int.ofNat 257360966959, Int.negSucc 236948008293, Int.ofNat 150255421675, Int.negSucc 69215625976, Int.ofNat 23375294725, Int.negSucc 5840660385, Int.ofNat 1139475679, Int.negSucc 173388907,
    Int.negSucc 19597794, Int.ofNat 54974014, Int.negSucc 29305324, Int.negSucc 14889990, Int.ofNat 28370728, Int.negSucc 10763746, Int.negSucc 2953865, Int.ofNat 4668210,
    Int.negSucc 6313528, Int.ofNat 4459951, Int.ofNat 2764290, Int.negSucc 5793075, Int.ofNat 1217470, Int.ofNat 3435551, Int.negSucc 2107939, Int.negSucc 932349,
    Int.ofNat 1291807, Int.negSucc 526404, Int.negSucc 436459, Int.ofNat 842685, Int.ofNat 77960, Int.negSucc 583604, Int.negSucc 20180, Int.ofNat 288798,
    Int.ofNat 18913, Int.negSucc 103290, Int.ofNat 4660, Int.ofNat 22685, Int.negSucc 10138, Int.negSucc 1022, Int.negSucc 801, Int.negSucc 784,
    Int.ofNat 3335, Int.negSucc 2137, Int.negSucc 1670, Int.ofNat 1214, Int.negSucc 12, Int.ofNat 71, Int.ofNat 329, Int.negSucc 63,
    Int.ofNat 15, Int.ofNat 25, Int.negSucc 17, Int.ofNat 6, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 410145606309, Int.negSucc 772540972030, Int.ofNat 561396430381, Int.negSucc 115994810640, Int.negSucc 434678299130, Int.ofNat 797233837398, Int.negSucc 775856805275, Int.ofNat 451255438855,
    Int.negSucc 82304363348, Int.negSucc 129871687390, Int.ofNat 161856740784, Int.negSucc 104690927251, Int.ofNat 45085692508, Int.negSucc 13491016813, Int.ofNat 2886155043, Int.negSucc 519209267,
    Int.ofNat 106952504, Int.negSucc 4893207, Int.negSucc 37560481, Int.ofNat 33845216, Int.negSucc 2173677, Int.negSucc 14980883, Int.ofNat 9839833, Int.negSucc 3714718,
    Int.negSucc 153795, Int.ofNat 4910425, Int.negSucc 4832344, Int.negSucc 868497, Int.ofNat 4268955, Int.negSucc 1076566, Int.negSucc 2225364, Int.ofNat 1300303,
    Int.ofNat 432632, Int.negSucc 1043104, Int.ofNat 453357, Int.ofNat 687183, Int.negSucc 513546, Int.negSucc 380155, Int.ofNat 281831, Int.ofNat 190617,
    Int.negSucc 104921, Int.negSucc 68600, Int.ofNat 40489, Int.ofNat 8144, Int.negSucc 15263, Int.ofNat 3296, Int.negSucc 660, Int.negSucc 33,
    Int.ofNat 2231, Int.negSucc 2863, Int.negSucc 512, Int.ofNat 1218, Int.negSucc 186, Int.ofNat 210, Int.ofNat 189, Int.negSucc 85,
    Int.ofNat 43, Int.negSucc 0, Int.negSucc 8, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 275108256742, Int.negSucc 553813364122, Int.ofNat 530017634854, Int.negSucc 416672425164, Int.ofNat 203475673157, Int.ofNat 37325821351, Int.negSucc 202711873149, Int.ofNat 239839698201,
    Int.negSucc 177419054451, Int.ofNat 86993656175, Int.negSucc 23061037246, Int.negSucc 2647322231, Int.ofNat 5601298979, Int.negSucc 2594982384, Int.ofNat 655369297, Int.negSucc 126822986,
    Int.ofNat 52029868, Int.negSucc 35774247, Int.ofNat 13921451, Int.ofNat 11705512, Int.negSucc 19846146, Int.ofNat 8872436, Int.ofNat 831416, Int.negSucc 4465919,
    Int.ofNat 6051017, Int.negSucc 3408729, Int.negSucc 2449903, Int.ofNat 4513751, Int.negSucc 205084, Int.negSucc 2797586, Int.ofNat 742923, Int.ofNat 1249948,
    Int.negSucc 963786, Int.negSucc 342070, Int.ofNat 1010083, Int.negSucc 25344, Int.negSucc 727040, Int.ofNat 63433, Int.ofNat 378299, Int.negSucc 7234,
    Int.negSucc 151050, Int.ofNat 1718, Int.ofNat 51322, Int.negSucc 14265, Int.negSucc 12424, Int.ofNat 7776, Int.negSucc 2168, Int.ofNat 633,
    Int.ofNat 1165, Int.negSucc 3101, Int.ofNat 555, Int.ofNat 1101, Int.negSucc 338, Int.ofNat 250, Int.ofNat 101, Int.negSucc 79,
    Int.ofNat 44, Int.negSucc 9, Int.negSucc 2, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 104677124827, Int.ofNat 195975371330, Int.negSucc 147873089078, Int.ofNat 58774965012, Int.ofNat 48619295458, Int.negSucc 127184305894, Int.ofNat 142485710908, Int.negSucc 101433352066,
    Int.ofNat 42219930260, Int.negSucc 146652198, Int.negSucc 14591315997, Int.ofNat 12132342813, Int.negSucc 5774860602, Int.ofNat 1807107353, Int.negSucc 391010575, Int.ofNat 70251032,
    Int.negSucc 15846807, Int.ofNat 93714, Int.ofNat 13793596, Int.negSucc 17698441, Int.ofNat 5329396, Int.ofNat 7138362, Int.negSucc 9585664, Int.ofNat 5895289,
    Int.negSucc 23422, Int.negSucc 4814528, Int.ofNat 4596267, Int.ofNat 683915, Int.negSucc 3166506, Int.ofNat 347539, Int.ofNat 1441510, Int.negSucc 411709,
    Int.negSucc 898342, Int.ofNat 686816, Int.ofNat 706353, Int.negSucc 743951, Int.negSucc 450361, Int.ofNat 491181, Int.ofNat 233800, Int.negSucc 210680,
    Int.negSucc 99516, Int.ofNat 78462, Int.ofNat 29284, Int.negSucc 35483, Int.negSucc 1308, Int.ofNat 9907, Int.negSucc 4222, Int.ofNat 1462,
    Int.negSucc 326, Int.negSucc 2693, Int.ofNat 1720, Int.ofNat 619, Int.negSucc 524, Int.ofNat 386, Int.ofNat 11, Int.negSucc 92,
    Int.ofNat 63, Int.negSucc 19, Int.negSucc 0, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 56786878848, Int.negSucc 100033456379, Int.ofNat 38344493468, Int.ofNat 93330639409, Int.negSucc 254106306402, Int.ofNat 351188490601, Int.negSucc 322803017568, Int.ofNat 196270246961,
    Int.negSucc 57475962560, Int.negSucc 25933708751, Int.ofNat 45308263080, Int.negSucc 31203256062, Int.ofNat 13677382450, Int.negSucc 4085645593, Int.ofNat 864048791, Int.negSucc 154227810,
    Int.ofNat 27507388, Int.ofNat 5893447, Int.negSucc 13421038, Int.ofNat 1100196, Int.ofNat 12800758, Int.negSucc 11911532, Int.ofNat 1611271, Int.ofNat 5984166,
    Int.negSucc 6901588, Int.ofNat 3144062, Int.ofNat 2529675, Int.negSucc 3886941, Int.ofNat 272594, Int.ofNat 1436759, Int.negSucc 224854, Int.negSucc 706758,
    Int.ofNat 20540, Int.ofNat 1044162, Int.negSucc 195341, Int.negSucc 1041039, Int.ofNat 286463, Int.ofNat 652116, Int.negSucc 181945, Int.negSucc 282870,
    Int.ofNat 74199, Int.ofNat 102656, Int.negSucc 33913, Int.negSucc 37044, Int.ofNat 18783, Int.ofNat 6651, Int.negSucc 7198, Int.ofNat 2118,
    Int.negSucc 1335, Int.negSucc 1284, Int.ofNat 2185, Int.negSucc 269, Int.negSucc 302, Int.ofNat 465, Int.negSucc 163, Int.negSucc 23,
    Int.ofNat 63, Int.negSucc 37, Int.ofNat 9, Int.ofNat 1, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p4 : List (List Int) := [
  [
    Int.ofNat 34178534763, Int.negSucc 86824792658, Int.ofNat 138045408991, Int.negSucc 193912708364, Int.ofNat 195759028979, Int.negSucc 101459804082, Int.negSucc 58332162801, Int.ofNat 194400326141,
    Int.negSucc 237198467326, Int.ofNat 190812592780, Int.negSucc 110976477936, Int.ofNat 47482997363, Int.negSucc 14851556757, Int.ofNat 3404332082, Int.negSucc 610030101, Int.ofNat 84292544,
    Int.ofNat 7800563, Int.negSucc 13184523, Int.negSucc 1802163, Int.ofNat 13223102, Int.negSucc 7791068, Int.negSucc 5601642, Int.ofNat 10533727, Int.negSucc 5377838,
    Int.negSucc 1055038, Int.ofNat 5009341, Int.negSucc 4121653, Int.negSucc 404736, Int.ofNat 2075261, Int.negSucc 756432, Int.negSucc 199669, Int.negSucc 129084,
    Int.ofNat 570621, Int.ofNat 565331, Int.negSucc 1180542, Int.negSucc 362461, Int.ofNat 1052623, Int.ofNat 105643, Int.negSucc 566022, Int.negSucc 1208,
    Int.ofNat 217577, Int.negSucc 9044, Int.negSucc 79559, Int.ofNat 4891, Int.ofNat 30184, Int.negSucc 7724, Int.negSucc 7482, Int.ofNat 4498,
    Int.negSucc 1904, Int.negSucc 183, Int.ofNat 1835, Int.negSucc 757, Int.ofNat 66, Int.ofNat 320, Int.negSucc 230, Int.ofNat 61,
    Int.ofNat 27, Int.negSucc 36, Int.ofNat 18, Int.negSucc 4, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 403189650744, Int.ofNat 760695033614, Int.negSucc 559760349345, Int.ofNat 140232312258, Int.ofNat 368499045769, Int.negSucc 687064252994, Int.ofNat 641830232177, Int.negSucc 326581842670,
    Int.negSucc 7047765236, Int.ofNat 178480176149, Int.negSucc 181139840745, Int.ofNat 109812857034, Int.negSucc 45818204329, Int.ofNat 13487634569, Int.negSucc 2844462918, Int.ofNat 474818259,
    Int.negSucc 73194037, Int.negSucc 758199, Int.ofNat 14705056, Int.negSucc 4531535, Int.negSucc 10299057, Int.ofNat 10792999, Int.ofNat 26151, Int.negSucc 6448349,
    Int.ofNat 5939022, Int.negSucc 2141973, Int.negSucc 2485080, Int.ofNat 3171699, Int.negSucc 1037527, Int.negSucc 433545, Int.ofNat 637741, Int.negSucc 252735,
    Int.ofNat 764682, Int.negSucc 604415, Int.negSucc 1107264, Int.ofNat 1058258, Int.ofNat 699266, Int.negSucc 803001, Int.negSucc 257148, Int.ofNat 389522,
    Int.ofNat 57469, Int.negSucc 140875, Int.negSucc 17847, Int.ofNat 47485, Int.ofNat 7561, Int.negSucc 19819, Int.ofNat 1169, Int.ofNat 5459,
    Int.negSucc 3603, Int.ofNat 916, Int.ofNat 1364, Int.negSucc 940, Int.ofNat 304, Int.ofNat 123, Int.negSucc 181, Int.ofNat 95,
    Int.negSucc 17, Int.negSucc 13, Int.ofNat 14, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 214378179692, Int.ofNat 425764445565, Int.negSucc 384638903869, Int.ofNat 254850207497, Int.negSucc 47666273083, Int.negSucc 149578152433, Int.ofNat 244497236010, Int.negSucc 216557704836,
    Int.ofNat 121878885096, Int.negSucc 34164959898, Int.negSucc 9982218799, Int.ofNat 17241344739, Int.negSucc 10167768357, Int.ofNat 3614812226, Int.negSucc 837797966, Int.ofNat 151108601,
    Int.negSucc 35425505, Int.ofNat 8175531, Int.ofNat 4631082, Int.negSucc 8221841, Int.ofNat 2534637, Int.ofNat 5658685, Int.negSucc 6760682, Int.ofNat 2585280,
    Int.ofNat 1201833, Int.negSucc 3934704, Int.ofNat 3180897, Int.negSucc 300142, Int.negSucc 1517148, Int.ofNat 1771496, Int.negSucc 586189, Int.negSucc 49813,
    Int.ofNat 406062, Int.negSucc 1358766, Int.ofNat 455886, Int.ofNat 1357077, Int.negSucc 719367, Int.negSucc 737676, Int.ofNat 512333, Int.ofNat 254015,
    Int.negSucc 238801, Int.negSucc 63561, Int.ofNat 75274, Int.ofNat 21047, Int.negSucc 21872, Int.negSucc 10586, Int.ofNat 9973, Int.ofNat 841,
    Int.negSucc 4163, Int.ofNat 2598, Int.ofNat 460, Int.negSucc 1006, Int.ofNat 517, Int.negSucc 30, Int.negSucc 120, Int.ofNat 90,
    Int.negSucc 34, Int.ofNat 3, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 43303207428, Int.ofNat 85855330590, Int.negSucc 73650745028, Int.ofNat 37299003592, Int.ofNat 12397814356, Int.negSucc 44822662612, Int.ofNat 40323056782, Int.negSucc 9413961250,
    Int.negSucc 20619906937, Int.ofNat 31912829148, Int.negSucc 26100197199, Int.ofNat 14608113872, Int.negSucc 5900487825, Int.ofNat 1730372647, Int.negSucc 371971717, Int.ofNat 66244072,
    Int.negSucc 10895285, Int.negSucc 1254155, Int.ofNat 3035815, Int.negSucc 1863232, Int.ofNat 2324508, Int.negSucc 2408105, Int.negSucc 265758, Int.ofNat 2657484,
    Int.negSucc 3823621, Int.ofNat 1957259, Int.ofNat 1450963, Int.negSucc 2819214, Int.ofNat 2010118, Int.ofNat 337592, Int.negSucc 1496919, Int.ofNat 936280,
    Int.negSucc 650060, Int.negSucc 444043, Int.ofNat 1561500, Int.negSucc 215626, Int.negSucc 1200123, Int.ofNat 402620, Int.ofNat 573015, Int.negSucc 291693,
    Int.negSucc 185808, Int.ofNat 126659, Int.ofNat 41500, Int.negSucc 31792, Int.negSucc 13592, Int.ofNat 5311, Int.ofNat 7717, Int.negSucc 4519,
    Int.negSucc 1600, Int.ofNat 3530, Int.negSucc 1006, Int.negSucc 718, Int.ofNat 782, Int.negSucc 238, Int.negSucc 83, Int.ofNat 116,
    Int.negSucc 52, Int.ofNat 7, Int.ofNat 5, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 96361482251, Int.ofNat 184158502428, Int.negSucc 132919655120, Int.ofNat 5977377642, Int.ofNat 166753914208, Int.negSucc 294284342780, Int.ofNat 304137962632, Int.negSucc 207597009688,
    Int.ofNat 81083009131, Int.ofNat 5296009778, Int.negSucc 33575261417, Int.ofNat 26703608693, Int.negSucc 12595609181, Int.ofNat 3956991743, Int.negSucc 863981308, Int.ofNat 162320314,
    Int.negSucc 40255296, Int.ofNat 6795318, Int.ofNat 6109247, Int.negSucc 5381506, Int.negSucc 712862, Int.ofNat 948692, Int.ofNat 2107530, Int.negSucc 2858891,
    Int.ofNat 140399, Int.ofNat 3078975, Int.negSucc 2947493, Int.ofNat 662360, Int.ofNat 1889659, Int.negSucc 2293152, Int.ofNat 367250, Int.ofNat 641409,
    Int.negSucc 975249, Int.ofNat 1082663, Int.ofNat 436150, Int.negSucc 1351764, Int.ofNat 65165, Int.ofNat 854664, Int.negSucc 210341, Int.negSucc 370810,
    Int.ofNat 153157, Int.ofNat 106430, Int.negSucc 63017, Int.negSucc 16607, Int.ofNat 10128, Int.ofNat 3737, Int.ofNat 970, Int.negSucc 4613,
    Int.ofNat 2055, Int.ofNat 2135, Int.negSucc 2238, Int.ofNat 444, Int.ofNat 613, Int.negSucc 548, Int.ofNat 151, Int.ofNat 66,
    Int.negSucc 86, Int.ofNat 41, Int.negSucc 7, Int.negSucc 3, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 31845579476, Int.negSucc 43572890899, Int.negSucc 19304327055, Int.ofNat 107909087656, Int.negSucc 162350601411, Int.ofNat 122090045907, Int.ofNat 4741350806, Int.negSucc 137930024932,
    Int.ofNat 198604491472, Int.negSucc 173753070449, Int.ofNat 107707439547, Int.negSucc 48997326596, Int.ofNat 16395064776, Int.negSucc 4043357386, Int.ofNat 766736476, Int.negSucc 113599177,
    Int.negSucc 1693528, Int.ofNat 14440699, Int.negSucc 6437058, Int.negSucc 3058792, Int.ofNat 3399762, Int.ofNat 1249284, Int.negSucc 1818255, Int.negSucc 1153997,
    Int.ofNat 3212793, Int.negSucc 1526276, Int.negSucc 1232490, Int.ofNat 2579456, Int.negSucc 1700076, Int.negSucc 825327, Int.ofNat 1597054, Int.negSucc 765959,
    Int.ofNat 180908, Int.ofNat 866838, Int.negSucc 1118409, Int.negSucc 326162, Int.ofNat 971451, Int.negSucc 31003, Int.negSucc 529199, Int.ofNat 112765,
    Int.ofNat 206605, Int.negSucc 83568, Int.negSucc 49309, Int.ofNat 34317, Int.negSucc 491, Int.negSucc 4185, Int.ofNat 2034, Int.negSucc 2146,
    Int.ofNat 2583, Int.negSucc 206, Int.negSucc 1481, Int.ofNat 1176, Int.negSucc 161, Int.negSucc 346, Int.ofNat 289, Int.negSucc 83,
    Int.negSucc 27, Int.ofNat 41, Int.negSucc 21, Int.ofNat 5, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 383676569488, Int.negSucc 725922372549, Int.ofNat 541408042407, Int.negSucc 153719942861, Int.negSucc 316860011062, Int.ofNat 610453634162, Int.negSucc 567133821460, Int.ofNat 276401743900,
    Int.ofNat 27423308032, Int.negSucc 178838934340, Int.ofNat 174729240542, Int.negSucc 104534869411, Int.ofNat 43349723007, Int.negSucc 12730738325, Int.ofNat 2684924104, Int.negSucc 449849513,
    Int.ofNat 70758633, Int.negSucc 1315990, Int.negSucc 12959862, Int.ofNat 7247741, Int.ofNat 3071885, Int.negSucc 3480866, Int.negSucc 1469714, Int.ofNat 2899719,
    Int.negSucc 18444, Int.negSucc 2459365, Int.ofNat 2105835, Int.negSucc 243680, Int.negSucc 1787483, Int.ofNat 1666523, Int.ofNat 33081, Int.negSucc 682551,
    Int.ofNat 855220, Int.negSucc 581125, Int.negSucc 618341, Int.ofNat 890017, Int.ofNat 167966, Int.negSucc 606773, Int.ofNat 32858, Int.ofNat 287727,
    Int.negSucc 66685, Int.negSucc 103157, Int.ofNat 50827, Int.ofNat 18009, Int.negSucc 24170, Int.ofNat 6857, Int.ofNat 3788, Int.negSucc 4061,
    Int.ofNat 2285, Int.negSucc 479, Int.negSucc 644, Int.ofNat 812, Int.negSucc 382, Int.negSucc 31, Int.ofNat 162, Int.negSucc 106,
    Int.ofNat 26, Int.ofNat 10, Int.negSucc 14, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 228977394032, Int.negSucc 451201689434, Int.ofNat 392775734612, Int.negSucc 226437874455, Int.negSucc 23642671513, Int.ofNat 243277926438, Int.negSucc 324454554915, Int.ofNat 257622597162,
    Int.negSucc 124860741470, Int.ofNat 17680168469, Int.ofNat 27574619173, Int.negSucc 27958651927, Int.ofNat 14611992513, Int.negSucc 4914291942, Int.ofNat 1114305935, Int.negSucc 201489327,
    Int.ofNat 46566619, Int.negSucc 10958072, Int.negSucc 2685383, Int.ofNat 5891263, Int.negSucc 1012843, Int.negSucc 2677039, Int.ofNat 1009729, Int.ofNat 1686953,
    Int.negSucc 2091856, Int.ofNat 350147, Int.ofNat 1077163, Int.negSucc 1559718, Int.ofNat 827137, Int.ofNat 686049, Int.negSucc 956920, Int.ofNat 494430,
    Int.negSucc 67605, Int.negSucc 688125, Int.ofNat 696782, Int.ofNat 303443, Int.negSucc 636287, Int.negSucc 18089, Int.ofNat 344080, Int.negSucc 54444,
    Int.negSucc 143137, Int.ofNat 49582, Int.ofNat 48596, Int.negSucc 37364, Int.negSucc 6191, Int.ofNat 19577, Int.negSucc 6948, Int.negSucc 3533,
    Int.ofNat 4695, Int.negSucc 1726, Int.negSucc 441, Int.ofNat 877, Int.negSucc 491, Int.ofNat 86, Int.ofNat 87, Int.negSucc 94,
    Int.ofNat 48, Int.negSucc 11, Int.negSucc 3, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p5 : List (List Int) := [
  [
    Int.negSucc 15397467635, Int.ofNat 23468017607, Int.negSucc 4054713326, Int.negSucc 18365599343, Int.ofNat 29682123118, Int.negSucc 20563957963, Int.negSucc 3869654817, Int.ofNat 27293308226,
    Int.negSucc 36326080244, Int.ofNat 30320232990, Int.negSucc 18025666396, Int.ofNat 7836725683, Int.negSucc 2487361248, Int.ofNat 580979059, Int.negSucc 103083829, Int.ofNat 7753883,
    Int.ofNat 6492313, Int.negSucc 2748830, Int.ofNat 53871, Int.ofNat 261596, Int.ofNat 144161, Int.negSucc 824577, Int.ofNat 636677, Int.negSucc 139596,
    Int.negSucc 598628, Int.ofNat 891247, Int.negSucc 642928, Int.ofNat 190829, Int.ofNat 745161, Int.negSucc 898107, Int.ofNat 188754, Int.ofNat 324246,
    Int.negSucc 671717, Int.ofNat 441337, Int.ofNat 445256, Int.negSucc 644426, Int.negSucc 94551, Int.ofNat 431612, Int.negSucc 55236, Int.negSucc 192359,
    Int.ofNat 57146, Int.ofNat 72031, Int.negSucc 37598, Int.negSucc 26643, Int.ofNat 27276, Int.ofNat 3861, Int.negSucc 14605, Int.ofNat 5597,
    Int.ofNat 3106, Int.negSucc 3930, Int.ofNat 1187, Int.ofNat 602, Int.negSucc 748, Int.ofNat 300, Int.ofNat 10, Int.negSucc 84,
    Int.ofNat 55, Int.negSucc 19, Int.ofNat 1, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 46307425946, Int.negSucc 91882190335, Int.ofNat 76464804514, Int.negSucc 25307264888, Int.negSucc 57218888103, Int.ofNat 134039320787, Int.negSucc 164547033803, Int.ofNat 139003901666,
    Int.negSucc 82966205158, Int.ofNat 31576865828, Int.negSucc 3264953582, Int.negSucc 4689627242, Int.ofNat 3563034131, Int.negSucc 1348012084, Int.ofNat 317553091, Int.negSucc 62198101,
    Int.ofNat 19031565, Int.negSucc 4823460, Int.negSucc 2970773, Int.ofNat 3656058, Int.negSucc 247475, Int.negSucc 2068654, Int.ofNat 1106961, Int.ofNat 149043,
    Int.negSucc 94360, Int.negSucc 77182, Int.ofNat 66227, Int.ofNat 502928, Int.negSucc 749405, Int.negSucc 3967, Int.ofNat 606105, Int.negSucc 580386,
    Int.ofNat 110783, Int.ofNat 560537, Int.negSucc 546323, Int.negSucc 230656, Int.ofNat 506335, Int.negSucc 12937, Int.negSucc 276539, Int.ofNat 72239,
    Int.ofNat 104192, Int.negSucc 46401, Int.negSucc 37617, Int.ofNat 24335, Int.ofNat 16942, Int.negSucc 17066, Int.negSucc 3110, Int.ofNat 10065,
    Int.negSucc 3544, Int.negSucc 2445, Int.ofNat 2775, Int.negSucc 708, Int.negSucc 524, Int.ofNat 543, Int.negSucc 182, Int.negSucc 34,
    Int.ofNat 69, Int.negSucc 37, Int.ofNat 9, Int.ofNat 1, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 197318446258, Int.ofNat 363511925712, Int.negSucc 244027860928, Int.ofNat 23731940144, Int.ofNat 207214423965, Int.negSucc 302048552608, Int.ofNat 202156837084, Int.ofNat 904649548,
    Int.negSucc 158989859017, Int.ofNat 197705721350, Int.negSucc 147193298214, Int.ofNat 76810192974, Int.negSucc 29063095388, Int.ofNat 8006050027, Int.negSucc 1630238116, Int.ofNat 258149730,
    Int.negSucc 24387178, Int.negSucc 9496952, Int.ofNat 7104588, Int.ofNat 1300168, Int.negSucc 4744968, Int.ofNat 1270122, Int.ofNat 1937207, Int.negSucc 1093671,
    Int.negSucc 269347, Int.ofNat 394428, Int.ofNat 244801, Int.negSucc 634798, Int.negSucc 83142, Int.ofNat 756006, Int.negSucc 438732, Int.negSucc 223580,
    Int.ofNat 593711, Int.negSucc 332124, Int.negSucc 367970, Int.ofNat 488438, Int.ofNat 92885, Int.negSucc 356401, Int.ofNat 49849, Int.ofNat 166963,
    Int.negSucc 63720, Int.negSucc 53870, Int.ofNat 31036, Int.ofNat 18864, Int.negSucc 11919, Int.negSucc 10343, Int.ofNat 9117, Int.ofNat 2978,
    Int.negSucc 6369, Int.ofNat 1885, Int.ofNat 1784, Int.negSucc 1819, Int.ofNat 439, Int.ofNat 351, Int.negSucc 361, Int.ofNat 128,
    Int.ofNat 14, Int.negSucc 42, Int.ofNat 24, Int.negSucc 7, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 400002650320, Int.ofNat 766185149813, Int.negSucc 596105538980, Int.ofNat 210324443841, Int.ofNat 285866749615, Int.negSucc 628167354396, Int.ofNat 632834549424, Int.negSucc 364452587626,
    Int.ofNat 50972200066, Int.ofNat 128188936464, Int.negSucc 150874372556, Int.ofNat 96690921202, Int.negSucc 41738969742, Int.ofNat 12578975125, Int.negSucc 2692299941, Int.ofNat 463948648,
    Int.negSucc 84139486, Int.ofNat 6207660, Int.ofNat 13717890, Int.negSucc 9165342, Int.negSucc 2800008, Int.ofNat 5889840, Int.negSucc 652403, Int.negSucc 2240140,
    Int.ofNat 895453, Int.ofNat 686425, Int.negSucc 829614, Int.negSucc 256823, Int.ofNat 947500, Int.negSucc 245828, Int.negSucc 581599, Int.ofNat 552204,
    Int.negSucc 22480, Int.negSucc 467669, Int.ofNat 349564, Int.ofNat 231185, Int.negSucc 363010, Int.negSucc 40723, Int.ofNat 232239, Int.negSucc 46426,
    Int.negSucc 97449, Int.ofNat 45873, Int.ofNat 24640, Int.negSucc 16921, Int.negSucc 6564, Int.ofNat 3483, Int.ofNat 5875, Int.negSucc 3811,
    Int.negSucc 2368, Int.ofNat 3584, Int.negSucc 1000, Int.negSucc 957, Int.ofNat 1015, Int.negSucc 318, Int.negSucc 123, Int.ofNat 178,
    Int.negSucc 86, Int.ofNat 13, Int.ofNat 11, Int.negSucc 10, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 97202833717, Int.ofNat 203660995547, Int.negSucc 210453556626, Int.ofNat 171363441317, Int.negSucc 64293899977, Int.negSucc 80927375397, Int.ofNat 197570338436, Int.negSucc 233482786632,
    Int.ofNat 190083453457, Int.negSucc 112496231607, Int.ofNat 47275955564, Int.negSucc 12576543608, Int.ofNat 1172330182, Int.ofNat 468412589, Int.negSucc 196173040, Int.ofNat 51866358,
    Int.negSucc 28168052, Int.ofNat 13260714, Int.ofNat 1651, Int.negSucc 6103240, Int.ofNat 3335412, Int.ofNat 1850581, Int.negSucc 2268274, Int.negSucc 144812,
    Int.ofNat 967171, Int.negSucc 264712, Int.negSucc 540333, Int.ofNat 621004, Int.ofNat 146527, Int.negSucc 636545, Int.ofNat 261335, Int.ofNat 226390,
    Int.negSucc 356599, Int.ofNat 122457, Int.ofNat 244220, Int.negSucc 231154, Int.negSucc 113010, Int.ofNat 203107, Int.ofNat 12004, Int.negSucc 125064,
    Int.ofNat 36890, Int.ofNat 45732, Int.negSucc 30789, Int.negSucc 3646, Int.ofNat 7964, Int.negSucc 1166, Int.ofNat 953, Int.negSucc 2533,
    Int.ofNat 823, Int.ofNat 1479, Int.negSucc 1610, Int.ofNat 401, Int.ofNat 428, Int.negSucc 457, Int.ofNat 165, Int.ofNat 34,
    Int.negSucc 74, Int.ofNat 43, Int.negSucc 12, Int.negSucc 1, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 233082313934, Int.negSucc 438278454982, Int.ofNat 323244230779, Int.negSucc 94937003079, Int.negSucc 169235806732, Int.ofNat 319773395949, Int.negSucc 275303675225, Int.ofNat 100379698355,
    Int.ofNat 65942758080, Int.negSucc 135350512848, Int.ofNat 116330253514, Int.negSucc 65804672886, Int.ofNat 26392505688, Int.negSucc 7594893549, Int.ofNat 1583572343, Int.negSucc 254075758,
    Int.ofNat 30848184, Int.ofNat 3138971, Int.negSucc 6183184, Int.ofNat 1985380, Int.ofNat 2409328, Int.negSucc 2004039, Int.negSucc 514688, Int.ofNat 911953,
    Int.ofNat 29625, Int.negSucc 465921, Int.ofNat 238956, Int.ofNat 272794, Int.negSucc 450256, Int.ofNat 50153, Int.ofNat 271215, Int.negSucc 205219,
    Int.ofNat 5941, Int.ofNat 153143, Int.negSucc 110525, Int.negSucc 87313, Int.ofNat 113253, Int.ofNat 43748, Int.negSucc 99990, Int.ofNat 4613,
    Int.ofNat 63542, Int.negSucc 31990, Int.negSucc 15953, Int.ofNat 23010, Int.negSucc 7067, Int.negSucc 3907, Int.ofNat 5277, Int.negSucc 2823,
    Int.ofNat 322, Int.ofNat 1021, Int.negSucc 1078, Int.ofNat 449, Int.ofNat 98, Int.negSucc 254, Int.ofNat 158, Int.negSucc 33,
    Int.negSucc 24, Int.ofNat 27, Int.negSucc 14, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 150503926766, Int.negSucc 288172170091, Int.ofNat 226596264626, Int.negSucc 91395856986, Int.negSucc 77249030672, Int.ofNat 187102974624, Int.negSucc 179585413307, Int.ofNat 84260995804,
    Int.ofNat 17312180992, Int.negSucc 67023366904, Int.ofNat 63480550408, Int.negSucc 37680313879, Int.ofNat 15615640856, Int.negSucc 4601928313, Int.ofNat 978101091, Int.negSucc 166282226,
    Int.ofNat 26009163, Int.ofNat 240957, Int.negSucc 4381595, Int.ofNat 1959704, Int.ofNat 1052640, Int.negSucc 1207592, Int.negSucc 236958, Int.ofNat 625075,
    Int.negSucc 31136, Int.negSucc 355700, Int.ofNat 260220, Int.negSucc 15487, Int.negSucc 141420, Int.ofNat 121416, Int.negSucc 34211, Int.ofNat 9482,
    Int.ofNat 16637, Int.negSucc 57175, Int.ofNat 26599, Int.ofNat 17259, Int.negSucc 2106, Int.negSucc 16415, Int.negSucc 12328, Int.ofNat 38804,
    Int.negSucc 11671, Int.negSucc 28563, Int.ofNat 28724, Int.ofNat 705, Int.negSucc 18387, Int.ofNat 11671, Int.ofNat 1928, Int.negSucc 6888,
    Int.ofNat 3683, Int.ofNat 422, Int.negSucc 1712, Int.ofNat 999, Int.negSucc 96, Int.negSucc 251, Int.ofNat 201, Int.negSucc 69,
    Int.negSucc 3, Int.ofNat 19, Int.negSucc 12, Int.ofNat 5, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 241787918267, Int.negSucc 462000941686, Int.ofNat 356747032990, Int.negSucc 123202549228, Int.negSucc 170278056245, Int.ofNat 362954769179, Int.negSucc 349997663786, Int.ofNat 179761643781,
    Int.ofNat 5815862356, Int.negSucc 102355577452, Int.ofNat 103944066442, Int.negSucc 63310665582, Int.ofNat 26583736820, Int.negSucc 7879754820, Int.ofNat 1672873810, Int.negSucc 285715986,
    Int.ofNat 48932378, Int.negSucc 1930145, Int.negSucc 8160273, Int.ofNat 4326259, Int.ofNat 2156368, Int.negSucc 2865874, Int.negSucc 287361, Int.ofNat 1522172,
    Int.negSucc 488909, Int.negSucc 478349, Int.ofNat 490777, Int.ofNat 29352, Int.negSucc 243955, Int.negSucc 19106, Int.ofNat 196350, Int.negSucc 44292,
    Int.negSucc 164952, Int.ofNat 154740, Int.ofNat 34619, Int.negSucc 136455, Int.ofNat 46004, Int.ofNat 47305, Int.negSucc 23561, Int.negSucc 7662,
    Int.negSucc 13689, Int.ofNat 19402, Int.ofNat 12516, Int.negSucc 27385, Int.ofNat 6319, Int.ofNat 14736, Int.negSucc 12595, Int.negSucc 159,
    Int.ofNat 6112, Int.negSucc 3685, Int.negSucc 167, Int.ofNat 1475, Int.negSucc 881, Int.ofNat 94, Int.ofNat 200, Int.negSucc 158,
    Int.ofNat 54, Int.ofNat 0, Int.negSucc 12, Int.ofNat 8, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p6 : List (List Int) := [
  [
    Int.ofNat 160447392282, Int.negSucc 319544724857, Int.ofNat 281909373943, Int.negSucc 154413559185, Int.negSucc 52909521555, Int.ofNat 249220247911, Int.negSucc 335743939000, Int.ofNat 288954856185,
    Int.negSucc 169302917991, Int.ofNat 58838015241, Int.ofNat 184445057, Int.negSucc 14411471772, Int.ofNat 9599383676, Int.negSucc 3530343334, Int.ofNat 828024270, Int.negSucc 158379062,
    Int.ofNat 44975168, Int.negSucc 12332473, Int.negSucc 3946839, Int.ofNat 7188265, Int.negSucc 1289174, Int.negSucc 3401183, Int.ofNat 1865008, Int.ofNat 988426,
    Int.negSucc 1265761, Int.ofNat 175156, Int.ofNat 556721, Int.negSucc 347611, Int.negSucc 279180, Int.ofNat 321592, Int.ofNat 124641, Int.negSucc 319087,
    Int.ofNat 107637, Int.ofNat 184845, Int.negSucc 221369, Int.negSucc 9984, Int.ofNat 153418, Int.negSucc 50302, Int.negSucc 51687, Int.ofNat 18410,
    Int.ofNat 16478, Int.ofNat 11540, Int.negSucc 23821, Int.negSucc 6029, Int.ofNat 24181, Int.negSucc 8787, Int.negSucc 10103, Int.ofNat 10670,
    Int.negSucc 1232, Int.negSucc 4120, Int.ofNat 3026, Int.negSucc 273, Int.negSucc 924, Int.ofNat 689, Int.negSucc 160, Int.negSucc 96,
    Int.ofNat 110, Int.negSucc 51, Int.ofNat 9, Int.ofNat 4, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 332654405924, Int.ofNat 620575854581, Int.negSucc 440856463616, Int.ofNat 94020844873, Int.ofNat 291797030092, Int.negSucc 486534944498, Int.ofNat 379103985850, Int.negSucc 87832732957,
    Int.negSucc 165259967564, Int.ofNat 252454462509, Int.negSucc 201625372523, Int.ofNat 109675979628, Int.negSucc 42792012131, Int.ofNat 12063652791, Int.negSucc 2488842324, Int.ofNat 400379882,
    Int.negSucc 45888021, Int.negSucc 8861744, Int.ofNat 10837242, Int.negSucc 1230520, Int.negSucc 5191396, Int.ofNat 2372920, Int.ofNat 2067802, Int.negSucc 1812714,
    Int.negSucc 263906, Int.ofNat 962072, Int.negSucc 353241, Int.negSucc 446573, Int.ofNat 371946, Int.ofNat 256627, Int.negSucc 368411, Int.negSucc 27547,
    Int.ofNat 299959, Int.negSucc 192563, Int.negSucc 117445, Int.ofNat 223288, Int.negSucc 22993, Int.negSucc 120787, Int.ofNat 43081, Int.ofNat 35932,
    Int.negSucc 6565, Int.negSucc 16809, Int.negSucc 10902, Int.ofNat 22393, Int.ofNat 1684, Int.negSucc 17926, Int.ofNat 8287, Int.ofNat 5753,
    Int.negSucc 7524, Int.ofNat 1659, Int.ofNat 2265, Int.negSucc 2041, Int.ofNat 431, Int.ofNat 427, Int.negSucc 412, Int.ofNat 142,
    Int.ofNat 20, Int.negSucc 50, Int.ofNat 29, Int.negSucc 8, Int.ofNat 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 421819328645, Int.ofNat 814901111523, Int.negSucc 655223920393, Int.ofNat 272875585105, Int.ofNat 238683929559, Int.negSucc 615536039630, Int.ofNat 659284119208, Int.negSucc 415253535037,
    Int.ofNat 102895249124, Int.ofNat 91388578815, Int.negSucc 131973139269, Int.ofNat 89764733102, Int.negSucc 40027428183, Int.ofNat 12316927577, Int.negSucc 2667197288, Int.ofNat 466364529,
    Int.negSucc 91031743, Int.ofNat 10506187, Int.ofNat 12743743, Int.negSucc 10352621, Int.negSucc 1669565, Int.ofNat 5954577, Int.negSucc 1126736, Int.negSucc 2394563,
    Int.ofNat 1400609, Int.ofNat 441586, Int.negSucc 952781, Int.ofNat 182532, Int.ofNat 601485, Int.negSucc 330002, Int.negSucc 312785, Int.ofNat 377539,
    Int.negSucc 10816, Int.negSucc 275856, Int.ofNat 199927, Int.ofNat 97987, Int.negSucc 183620, Int.ofNat 8068, Int.ofNat 86504, Int.negSucc 15472,
    Int.negSucc 27743, Int.negSucc 5457, Int.ofNat 17322, Int.ofNat 8710, Int.negSucc 17761, Int.ofNat 543, Int.ofNat 11372, Int.negSucc 6220,
    Int.negSucc 2531, Int.ofNat 4421, Int.negSucc 1523, Int.negSucc 846, Int.ofNat 1094, Int.negSucc 405, Int.negSucc 87, Int.ofNat 179,
    Int.negSucc 97, Int.ofNat 19, Int.ofNat 9, Int.negSucc 11, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 43832690236, Int.negSucc 66295924507, Int.ofNat 2218510112, Int.ofNat 84242520213, Int.negSucc 135579381851, Int.ofNat 97761792639, Int.ofNat 18401740127, Int.negSucc 137651915588,
    Int.ofNat 188751465752, Int.negSucc 161965714286, Int.ofNat 99171261819, Int.negSucc 44648353925, Int.ofNat 14782872115, Int.negSucc 3603581083, Int.ofNat 672479825, Int.negSucc 93130413,
    Int.negSucc 5259869, Int.ofNat 12047137, Int.negSucc 3410053, Int.negSucc 3687160, Int.ofNat 3698324, Int.ofNat 682484, Int.negSucc 2241182, Int.ofNat 429386,
    Int.ofNat 850460, Int.negSucc 598718, Int.negSucc 141868, Int.ofNat 480644, Int.negSucc 73720, Int.negSucc 360560, Int.ofNat 195179, Int.ofNat 160773,
    Int.negSucc 241306, Int.ofNat 55668, Int.ofNat 159566, Int.negSucc 140238, Int.negSucc 46703, Int.ofNat 99439, Int.negSucc 1861, Int.negSucc 39404,
    Int.negSucc 1084, Int.ofNat 14105, Int.ofNat 9030, Int.negSucc 11836, Int.negSucc 6012, Int.ofNat 11454, Int.negSucc 1287, Int.negSucc 6138,
    Int.ofNat 4042, Int.ofNat 659, Int.negSucc 2164, Int.ofNat 1022, Int.ofNat 195, Int.negSucc 485, Int.ofNat 246, Int.negSucc 9,
    Int.negSucc 66, Int.ofNat 49, Int.negSucc 17, Int.ofNat 0, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 293379273835, Int.negSucc 556590791164, Int.ofNat 422410151859, Int.negSucc 140575490047, Int.negSucc 202002513665, Int.ofNat 417535777223, Int.negSucc 390625873819, Int.ofNat 185833826830,
    Int.ofNat 28355699011, Int.negSucc 133510969301, Int.ofNat 127980644644, Int.negSucc 76119357370, Int.ofNat 31522116934, Int.negSucc 9272362638, Int.ofNat 1960769829, Int.negSucc 324150884,
    Int.ofNat 46825848, Int.ofNat 556476, Int.negSucc 8032947, Int.ofNat 3767728, Int.ofNat 2505457, Int.negSucc 2888332, Int.negSucc 398121, Int.ofNat 1458650,
    Int.negSucc 351069, Int.negSucc 491752, Int.ofNat 445118, Int.ofNat 103612, Int.negSucc 374136, Int.ofNat 43942, Int.ofNat 256732, Int.negSucc 151680,
    Int.negSucc 80023, Int.ofNat 170042, Int.negSucc 57531, Int.negSucc 98884, Int.ofNat 84458, Int.ofNat 31009, Int.negSucc 49603, Int.negSucc 7134,
    Int.ofNat 18558, Int.ofNat 6645, Int.negSucc 7701, Int.negSucc 7483, Int.ofNat 7354, Int.ofNat 3320, Int.negSucc 6311, Int.ofNat 1170,
    Int.ofNat 2655, Int.negSucc 1985, Int.negSucc 32, Int.ofNat 806, Int.negSucc 460, Int.negSucc 2, Int.ofNat 152, Int.negSucc 96,
    Int.ofNat 20, Int.ofNat 12, Int.negSucc 13, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 195466699815, Int.negSucc 381564605709, Int.ofNat 319991273581, Int.negSucc 160923885690, Int.negSucc 63172142308, Int.ofNat 242069016489, Int.negSucc 284440360162, Int.ofNat 198187006640,
    Int.negSucc 69985642208, Int.negSucc 18529714643, Int.ofNat 44907681094, Int.negSucc 33732387841, Int.ofNat 15796799173, Int.negSucc 5012234317, Int.ofNat 1106699531, Int.negSucc 198102622,
    Int.ofNat 41321815, Int.negSucc 5907181, Int.negSucc 5061520, Int.ofNat 4879400, Int.ofNat 138359, Int.negSucc 2586069, Int.ofNat 816861, Int.ofNat 916879,
    Int.negSucc 678213, Int.negSucc 106753, Int.ofNat 401517, Int.negSucc 158748, Int.negSucc 221131, Int.ofNat 216761, Int.ofNat 61567, Int.negSucc 169014,
    Int.ofNat 65110, Int.ofNat 64999, Int.negSucc 94718, Int.ofNat 7811, Int.ofNat 62175, Int.negSucc 24418, Int.negSucc 28340, Int.ofNat 15544,
    Int.ofNat 11851, Int.negSucc 5864, Int.negSucc 7426, Int.ofNat 3280, Int.ofNat 4973, Int.negSucc 3699, Int.negSucc 1527, Int.ofNat 2671,
    Int.negSucc 516, Int.negSucc 956, Int.ofNat 718, Int.negSucc 8, Int.negSucc 268, Int.ofNat 166, Int.negSucc 14, Int.negSucc 43,
    Int.ofNat 33, Int.negSucc 11, Int.negSucc 0, Int.ofNat 2, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8632606468, Int.ofNat 6787848359, Int.ofNat 21646262090, Int.negSucc 54344708068, Int.ofNat 66435665166, Int.negSucc 40293957103, Int.negSucc 13776378266, Int.ofNat 62909134737,
    Int.negSucc 80429871260, Int.ofNat 66107476390, Int.negSucc 38991978791, Int.ofNat 16877755504, Int.negSucc 5343336124, Int.ofNat 1245362355, Int.negSucc 225567258, Int.ofNat 25564186,
    Int.ofNat 8345493, Int.negSucc 6497416, Int.ofNat 605428, Int.ofNat 2263236, Int.negSucc 1574691, Int.negSucc 556189, Int.ofNat 1053897, Int.negSucc 82732,
    Int.negSucc 443777, Int.ofNat 225654, Int.ofNat 105751, Int.negSucc 215914, Int.ofNat 39291, Int.ofNat 153017, Int.negSucc 98373, Int.negSucc 48159,
    Int.ofNat 86411, Int.negSucc 28049, Int.negSucc 42421, Int.ofNat 46441, Int.ofNat 9962, Int.negSucc 33950, Int.ofNat 2796, Int.ofNat 16964,
    Int.negSucc 3038, Int.negSucc 7516, Int.ofNat 971, Int.ofNat 4231, Int.negSucc 740, Int.negSucc 2518, Int.ofNat 1124, Int.ofNat 1036,
    Int.negSucc 1030, Int.negSucc 37, Int.ofNat 502, Int.negSucc 256, Int.negSucc 61, Int.ofNat 138, Int.negSucc 66, Int.negSucc 3,
    Int.ofNat 24, Int.negSucc 16, Int.ofNat 5, Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 191140073109, Int.ofNat 365693486049, Int.negSucc 286380180627, Int.ofNat 111939727524, Int.ofNat 107310367579, Int.negSucc 253328486333, Int.ofNat 248738599839, Int.negSucc 128120068317,
    Int.negSucc 5202427713, Int.ofNat 74792914577, Int.negSucc 75787274558, Int.ofNat 46185668394, Int.negSucc 19424622878, Int.ofNat 5774925554, Int.negSucc 1231720865, Int.ofNat 209569227,
    Int.negSucc 33771243, Int.ofNat 572053, Int.ofNat 5561419, Int.negSucc 2859613, Int.negSucc 1463741, Int.ofNat 2001917, Int.ofNat 105921, Int.negSucc 951912,
    Int.ofNat 274705, Int.ofNat 310465, Int.negSucc 295941, Int.negSucc 38450, Int.ofNat 228259, Int.negSucc 64572, Int.negSucc 125916, Int.ofNat 93953,
    Int.ofNat 27160, Int.negSucc 76593, Int.ofNat 27943, Int.ofNat 42340, Int.negSucc 38904, Int.negSucc 13924, Int.ofNat 26345, Int.ofNat 1129,
    Int.negSucc 11930, Int.ofNat 862, Int.ofNat 4142, Int.ofNat 347, Int.negSucc 1932, Int.negSucc 710, Int.ofNat 1696, Int.negSucc 151,
    Int.negSucc 979, Int.ofNat 613, Int.ofNat 129, Int.negSucc 351, Int.ofNat 162, Int.ofNat 32, Int.negSucc 79, Int.ofNat 43,
    Int.negSucc 5, Int.negSucc 8, Int.ofNat 7, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p7 : List (List Int) := [
  [
    Int.negSucc 43699683976, Int.ofNat 89113997881, Int.negSucc 86102371192, Int.ofNat 63310565390, Int.negSucc 17286608957, Int.negSucc 35676794903, Int.ofNat 70875933627, Int.negSucc 74937595242,
    Int.ofNat 54625332694, Int.negSucc 27955043974, Int.ofNat 8967980843, Int.negSucc 722313162, Int.negSucc 912207828, Int.ofNat 516560658, Int.negSucc 139622480, Int.ofNat 28934954,
    Int.negSucc 10270683, Int.ofNat 3800073, Int.ofNat 311814, Int.negSucc 1823666, Int.ofNat 776990, Int.ofNat 691067, Int.negSucc 647601, Int.negSucc 115821,
    Int.ofNat 332187, Int.negSucc 95133, Int.negSucc 126572, Int.ofNat 138738, Int.ofNat 24928, Int.negSucc 114260, Int.ofNat 29319, Int.ofNat 59035,
    Int.negSucc 49849, Int.negSucc 8443, Int.ofNat 43277, Int.negSucc 18172, Int.negSucc 23779, Int.ofNat 20857, Int.ofNat 7737, Int.negSucc 12819,
    Int.negSucc 381, Int.ofNat 4331, Int.ofNat 176, Int.negSucc 774, Int.negSucc 1637, Int.ofNat 1306, Int.ofNat 877, Int.negSucc 1467,
    Int.ofNat 356, Int.ofNat 563, Int.negSucc 520, Int.ofNat 79, Int.ofNat 165, Int.negSucc 143, Int.ofNat 41, Int.ofNat 18,
    Int.negSucc 26, Int.ofNat 14, Int.negSucc 3, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 58770254407, Int.negSucc 111419342400, Int.ofNat 84072123152, Int.negSucc 26320723185, Int.negSucc 44455908513, Int.ofNat 89879573185, Int.negSucc 85652194151, Int.ofNat 44035455817,
    Int.ofNat 814121456, Int.negSucc 24086214815, Int.ofNat 24571773299, Int.negSucc 14965663035, Int.ofNat 6281937521, Int.negSucc 1865647085, Int.ofNat 398032121, Int.negSucc 66379216,
    Int.ofNat 9404323, Int.ofNat 301009, Int.negSucc 1664933, Int.ofNat 731613, Int.ofNat 547795, Int.negSucc 598664, Int.negSucc 104141, Int.ofNat 311604,
    Int.negSucc 59548, Int.negSucc 115747, Int.ofNat 93448, Int.ofNat 27092, Int.negSucc 83444, Int.ofNat 10974, Int.ofNat 53608, Int.negSucc 29807,
    Int.negSucc 18506, Int.ofNat 32386, Int.negSucc 6440, Int.negSucc 22334, Int.ofNat 14648, Int.ofNat 10344, Int.negSucc 12556, Int.negSucc 1387,
    Int.ofNat 5523, Int.negSucc 892, Int.negSucc 257, Int.negSucc 1304, Int.ofNat 371, Int.ofNat 1603, Int.negSucc 1446, Int.negSucc 138,
    Int.ofNat 932, Int.negSucc 531, Int.negSucc 90, Int.ofNat 289, Int.negSucc 160, Int.ofNat 6, Int.ofNat 49, Int.negSucc 37,
    Int.ofNat 12, Int.ofNat 0, Int.negSucc 2, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1484303826, Int.negSucc 4029285023, Int.ofNat 6973125662, Int.negSucc 10192560681, Int.ofNat 10332232021, Int.negSucc 4994352366, Int.negSucc 4046596969, Int.ofNat 11680796788,
    Int.negSucc 13954799033, Int.ofNat 11142657853, Int.negSucc 6459923823, Int.ofNat 2758958071, Int.negSucc 859728730, Int.ofNat 194266528, Int.negSucc 33347043, Int.ofNat 4348087,
    Int.ofNat 320954, Int.negSucc 674167, Int.ofNat 215502, Int.ofNat 246124, Int.negSucc 237568, Int.negSucc 69184, Int.ofNat 151005, Int.negSucc 11664,
    Int.negSucc 64519, Int.ofNat 35820, Int.ofNat 18324, Int.negSucc 36812, Int.negSucc 533, Int.ofNat 30132, Int.negSucc 10712, Int.negSucc 15591,
    Int.ofNat 16242, Int.ofNat 491, Int.negSucc 13357, Int.ofNat 6159, Int.ofNat 8844, Int.negSucc 8383, Int.negSucc 2525, Int.ofNat 5638,
    Int.negSucc 1489, Int.negSucc 325, Int.negSucc 267, Int.negSucc 545, Int.ofNat 1698, Int.negSucc 984, Int.negSucc 584, Int.ofNat 1070,
    Int.negSucc 422, Int.negSucc 249, Int.ofNat 369, Int.negSucc 155, Int.negSucc 31, Int.ofNat 77, Int.negSucc 45, Int.ofNat 10,
    Int.ofNat 4, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1946722522, Int.negSucc 3907946073, Int.ofNat 3991309850, Int.negSucc 4254402555, Int.ofNat 4759946001, Int.negSucc 5301343359, Int.ofNat 5402858633, Int.negSucc 4707088544,
    Int.ofNat 3357367506, Int.negSucc 1901971778, Int.ofNat 831911502, Int.negSucc 272553009, Int.ofNat 65355537, Int.negSucc 11650501, Int.ofNat 1447815, Int.ofNat 154288,
    Int.negSucc 203264, Int.ofNat 34482, Int.ofNat 81544, Int.negSucc 65194, Int.negSucc 31087, Int.ofNat 53822, Int.ofNat 3325, Int.negSucc 28702,
    Int.ofNat 11148, Int.ofNat 8778, Int.negSucc 11549, Int.negSucc 2278, Int.ofNat 12353, Int.negSucc 1732, Int.negSucc 9687, Int.ofNat 6900,
    Int.ofNat 1580, Int.negSucc 5610, Int.ofNat 1236, Int.ofNat 5295, Int.negSucc 3559, Int.negSucc 3277, Int.ofNat 4732, Int.negSucc 1164,
    Int.negSucc 870, Int.ofNat 758, Int.negSucc 1030, Int.ofNat 1290, Int.negSucc 342, Int.negSucc 871, Int.ofNat 990, Int.negSucc 229,
    Int.negSucc 375, Int.ofNat 395, Int.negSucc 125, Int.negSucc 68, Int.ofNat 97, Int.negSucc 50, Int.ofNat 7, Int.ofNat 8,
    Int.negSucc 8, Int.ofNat 3, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1054215365, Int.ofNat 2087705562, Int.negSucc 2025040074, Int.ofNat 1916906729, Int.negSucc 1750530310, Int.ofNat 1504511453, Int.negSucc 1172532413, Int.ofNat 794021937,
    Int.negSucc 447818836, Int.ofNat 201807333, Int.negSucc 69699334, Int.ofNat 17781932, Int.negSucc 3307029, Int.ofNat 400936, Int.ofNat 50604, Int.negSucc 50016,
    Int.negSucc 349, Int.ofNat 22252, Int.negSucc 14485, Int.negSucc 9555, Int.ofNat 13097, Int.ofNat 4333, Int.negSucc 11880, Int.ofNat 3067,
    Int.ofNat 3366, Int.negSucc 3316, Int.negSucc 545, Int.ofNat 2766, Int.ofNat 1539, Int.negSucc 5551, Int.ofNat 3105, Int.ofNat 853,
    Int.negSucc 1912, Int.ofNat 191, Int.ofNat 1659, Int.negSucc 126, Int.negSucc 3094, Int.ofNat 3066, Int.negSucc 219, Int.negSucc 1449,
    Int.ofNat 1298, Int.negSucc 977, Int.ofNat 627, Int.ofNat 232, Int.negSucc 944, Int.ofNat 749, Int.negSucc 9, Int.negSucc 448,
    Int.ofNat 370, Int.negSucc 78, Int.negSucc 100, Int.ofNat 110, Int.negSucc 49, Int.ofNat 2, Int.ofNat 12, Int.negSucc 10,
    Int.ofNat 4, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 232573656, Int.negSucc 454480155, Int.ofNat 423089853, Int.negSucc 372806453, Int.ofNat 306933862, Int.negSucc 231087283, Int.ofNat 154352411, Int.negSucc 88099289,
    Int.ofNat 41182609, Int.negSucc 15044436, Int.ofNat 4099323, Int.negSucc 799720, Int.ofNat 98745, Int.ofNat 12108, Int.negSucc 8218, Int.negSucc 3013,
    Int.ofNat 7101, Int.negSucc 3642, Int.negSucc 973, Int.ofNat 1434, Int.ofNat 2222, Int.negSucc 3865, Int.negSucc 282, Int.ofNat 2193,
    Int.negSucc 2474, Int.ofNat 1348, Int.negSucc 1258, Int.ofNat 2144, Int.negSucc 2932, Int.ofNat 1183, Int.ofNat 849, Int.negSucc 1340,
    Int.ofNat 941, Int.negSucc 637, Int.ofNat 1225, Int.negSucc 2015, Int.ofNat 1213, Int.ofNat 723, Int.negSucc 1663, Int.ofNat 1234,
    Int.negSucc 545, Int.negSucc 15, Int.ofNat 576, Int.negSucc 811, Int.ofNat 430, Int.ofNat 183, Int.negSucc 459, Int.ofNat 303,
    Int.negSucc 21, Int.negSucc 124, Int.ofNat 112, Int.negSucc 44, Int.negSucc 2, Int.ofNat 15, Int.negSucc 11, Int.ofNat 4,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 33529376, Int.ofNat 64805081, Int.negSucc 58350935, Int.ofNat 48583685, Int.negSucc 36892352, Int.ofNat 25002577, Int.negSucc 14673011, Int.ofNat 7171730,
    Int.negSucc 2785462, Int.ofNat 814723, Int.negSucc 170237, Int.ofNat 22764, Int.ofNat 223, Int.ofNat 41, Int.negSucc 2406, Int.ofNat 2321,
    Int.negSucc 1007, Int.negSucc 163, Int.ofNat 813, Int.negSucc 407, Int.ofNat 866, Int.negSucc 2024, Int.ofNat 2926, Int.negSucc 2546,
    Int.ofNat 2109, Int.negSucc 1609, Int.ofNat 1228, Int.negSucc 691, Int.negSucc 458, Int.ofNat 1529, Int.negSucc 1742, Int.ofNat 1499,
    Int.negSucc 1200, Int.ofNat 953, Int.negSucc 618, Int.negSucc 206, Int.ofNat 1187, Int.negSucc 1392, Int.ofNat 754, Int.negSucc 15,
    Int.negSucc 439, Int.ofNat 646, Int.negSucc 542, Int.ofNat 120, Int.ofNat 306, Int.negSucc 411, Int.ofNat 209, Int.ofNat 34,
    Int.negSucc 137, Int.ofNat 105, Int.negSucc 35, Int.negSucc 7, Int.ofNat 18, Int.negSucc 12, Int.ofNat 4, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3624240, Int.negSucc 6935225, Int.ofNat 6056391, Int.negSucc 4787808, Int.ofNat 3372864, Int.negSucc 2068969, Int.ofNat 1067582, Int.negSucc 444203,
    Int.ofNat 140123, Int.negSucc 32198, Int.ofNat 4237, Int.negSucc 458, Int.negSucc 721, Int.negSucc 101, Int.negSucc 1097, Int.ofNat 1104,
    Int.negSucc 2129, Int.ofNat 2073, Int.negSucc 2410, Int.ofNat 2382, Int.negSucc 2456, Int.ofNat 2358, Int.negSucc 1612, Int.ofNat 1035,
    Int.negSucc 189, Int.negSucc 381, Int.ofNat 1065, Int.negSucc 1544, Int.ofNat 1858, Int.negSucc 1639, Int.ofNat 1147, Int.negSucc 598,
    Int.ofNat 53, Int.ofNat 433, Int.negSucc 855, Int.ofNat 1068, Int.negSucc 805, Int.ofNat 173, Int.ofNat 368, Int.negSucc 572,
    Int.ofNat 498, Int.negSucc 235, Int.negSucc 113, Int.ofNat 345, Int.negSucc 318, Int.ofNat 110, Int.ofNat 79, Int.negSucc 137,
    Int.ofNat 91, Int.negSucc 24, Int.negSucc 12, Int.ofNat 19, Int.negSucc 12, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p8 : List (List Int) := [
  [
    Int.negSucc 311509, Int.ofNat 588220, Int.negSucc 499721, Int.ofNat 372785, Int.negSucc 244159, Int.ofNat 132532, Int.negSucc 59782, Int.ofNat 18166,
    Int.negSucc 4082, Int.negSucc 2094, Int.ofNat 1431, Int.negSucc 3090, Int.ofNat 1918, Int.negSucc 3091, Int.ofNat 2336, Int.negSucc 2831,
    Int.ofNat 2337, Int.negSucc 2058, Int.ofNat 1799, Int.negSucc 952, Int.ofNat 811, Int.ofNat 362, Int.negSucc 489, Int.ofNat 1429,
    Int.negSucc 1401, Int.ofNat 1811, Int.negSucc 1561, Int.ofNat 1384, Int.negSucc 839, Int.ofNat 276, Int.ofNat 239, Int.negSucc 615,
    Int.ofNat 811, Int.negSucc 800, Int.ofNat 591, Int.negSucc 197, Int.negSucc 242, Int.ofNat 494, Int.negSucc 464, Int.ofNat 247,
    Int.ofNat 21, Int.negSucc 239, Int.ofNat 308, Int.negSucc 204, Int.ofNat 20, Int.ofNat 107, Int.negSucc 125, Int.ofNat 71,
    Int.negSucc 12, Int.negSucc 16, Int.ofNat 19, Int.negSucc 11, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 21243, Int.negSucc 37242, Int.ofNat 32292, Int.negSucc 19965, Int.ofNat 12846, Int.negSucc 3060, Int.ofNat 1155, Int.ofNat 3147,
    Int.negSucc 1382, Int.ofNat 3629, Int.negSucc 1466, Int.ofNat 3147, Int.negSucc 1301, Int.ofNat 2329, Int.negSucc 953, Int.ofNat 1179,
    Int.negSucc 380, Int.negSucc 127, Int.ofNat 322, Int.negSucc 1274, Int.ofNat 971, Int.negSucc 1917, Int.ofNat 1275, Int.negSucc 1792,
    Int.ofNat 1031, Int.negSucc 1015, Int.ofNat 324, Int.negSucc 5, Int.negSucc 449, Int.ofNat 656, Int.negSucc 725, Int.ofNat 620,
    Int.negSucc 387, Int.ofNat 89, Int.ofNat 196, Int.negSucc 383, Int.ofNat 394, Int.negSucc 235, Int.ofNat 9, Int.ofNat 176,
    Int.negSucc 260, Int.ofNat 222, Int.negSucc 93, Int.negSucc 45, Int.ofNat 116, Int.negSucc 104, Int.ofNat 50, Int.negSucc 1,
    Int.negSucc 19, Int.ofNat 18, Int.negSucc 10, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 446, Int.ofNat 878, Int.negSucc 233, Int.negSucc 129, Int.ofNat 870, Int.negSucc 840, Int.ofNat 1272, Int.negSucc 730,
    Int.ofNat 1062, Int.negSucc 256, Int.ofNat 645, Int.ofNat 310, Int.ofNat 114, Int.ofNat 880, Int.negSucc 472, Int.ofNat 1343,
    Int.negSucc 986, Int.ofNat 1565, Int.negSucc 1262, Int.ofNat 1445, Int.negSucc 1163, Int.ofNat 971, Int.negSucc 676, Int.ofNat 283,
    Int.negSucc 8, Int.negSucc 344, Int.ofNat 501, Int.negSucc 622, Int.ofNat 568, Int.negSucc 429, Int.ofNat 213, Int.ofNat 14,
    Int.negSucc 203, Int.ofNat 305, Int.negSucc 296, Int.ofNat 184, Int.negSucc 12, Int.negSucc 143, Int.ofNat 221, Int.negSucc 206,
    Int.ofNat 119, Int.negSucc 4, Int.negSucc 82, Int.ofNat 108, Int.negSucc 79, Int.ofNat 29, Int.ofNat 7, Int.negSucc 20,
    Int.ofNat 16, Int.negSucc 8, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 344, Int.negSucc 1684, Int.negSucc 686, Int.negSucc 1725, Int.negSucc 623, Int.negSucc 1862, Int.negSucc 436, Int.negSucc 2063,
    Int.negSucc 146, Int.negSucc 2224, Int.ofNat 203, Int.negSucc 2247, Int.ofNat 560, Int.negSucc 2050, Int.ofNat 841, Int.negSucc 1595,
    Int.ofNat 944, Int.negSucc 927, Int.ofNat 799, Int.negSucc 188, Int.ofNat 427, Int.ofNat 415, Int.negSucc 22, Int.ofNat 705,
    Int.negSucc 321, Int.ofNat 625, Int.negSucc 311, Int.ofNat 284, Int.negSucc 48, Int.negSucc 84, Int.ofNat 202, Int.negSucc 240,
    Int.ofNat 205, Int.negSucc 110, Int.negSucc 14, Int.ofNat 127, Int.negSucc 190, Int.ofNat 182, Int.negSucc 117, Int.ofNat 27,
    Int.ofNat 52, Int.negSucc 94, Int.ofNat 88, Int.negSucc 52, Int.ofNat 11, Int.ofNat 13, Int.negSucc 19, Int.ofNat 14,
    Int.negSucc 6, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 87, Int.ofNat 2057, Int.negSucc 207, Int.ofNat 2010, Int.negSucc 304, Int.ofNat 1905, Int.negSucc 453, Int.ofNat 1718,
    Int.negSucc 622, Int.ofNat 1427, Int.negSucc 766, Int.ofNat 1024, Int.negSucc 831, Int.ofNat 534, Int.negSucc 766, Int.ofNat 26,
    Int.negSucc 558, Int.negSucc 399, Int.negSucc 254, Int.negSucc 639, Int.ofNat 33, Int.negSucc 637, Int.ofNat 176, Int.negSucc 422,
    Int.ofNat 120, Int.negSucc 115, Int.negSucc 53, Int.ofNat 120, Int.negSucc 172, Int.ofNat 168, Int.negSucc 118, Int.ofNat 37,
    Int.ofNat 53, Int.negSucc 127, Int.ofNat 164, Int.negSucc 154, Int.ofNat 103, Int.negSucc 31, Int.negSucc 36, Int.ofNat 77,
    Int.negSucc 85, Int.ofNat 63, Int.negSucc 28, Int.negSucc 1, Int.ofNat 16, Int.negSucc 17, Int.ofNat 11, Int.negSucc 5,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 235, Int.negSucc 832, Int.ofNat 496, Int.negSucc 707, Int.ofNat 567, Int.negSucc 465, Int.ofNat 665, Int.negSucc 127,
    Int.ofNat 761, Int.ofNat 265, Int.ofNat 815, Int.ofNat 642, Int.ofNat 785, Int.ofNat 913, Int.ofNat 649, Int.ofNat 997,
    Int.ofNat 424, Int.ofNat 856, Int.ofNat 177, Int.ofNat 538, Int.ofNat 2, Int.ofNat 169, Int.negSucc 38, Int.negSucc 104,
    Int.ofNat 20, Int.negSucc 196, Int.ofNat 69, Int.negSucc 124, Int.ofNat 21, Int.ofNat 21, Int.negSucc 89, Int.ofNat 129,
    Int.negSucc 143, Int.ofNat 125, Int.negSucc 81, Int.ofNat 23, Int.ofNat 30, Int.negSucc 66, Int.ofNat 77, Int.negSucc 64,
    Int.ofNat 38, Int.negSucc 10, Int.negSucc 9, Int.ofNat 16, Int.negSucc 14, Int.ofNat 8, Int.negSucc 3, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 104, Int.negSucc 1, Int.negSucc 217, Int.negSucc 70, Int.negSucc 239, Int.negSucc 198, Int.negSucc 272, Int.negSucc 362,
    Int.negSucc 306, Int.negSucc 528, Int.negSucc 330, Int.negSucc 649, Int.negSucc 333, Int.negSucc 676, Int.negSucc 305, Int.negSucc 582,
    Int.negSucc 247, Int.negSucc 380, Int.negSucc 175, Int.negSucc 135, Int.negSucc 106, Int.ofNat 55, Int.negSucc 50, Int.ofNat 117,
    Int.ofNat 2, Int.ofNat 54, Int.ofNat 63, Int.negSucc 57, Int.ofNat 117, Int.negSucc 122, Int.ofNat 121, Int.negSucc 95,
    Int.ofNat 55, Int.negSucc 8, Int.negSucc 32, Int.ofNat 60, Int.negSucc 69, Int.ofNat 61, Int.negSucc 40, Int.ofNat 17,
    Int.ofNat 2, Int.negSucc 13, Int.ofNat 15, Int.negSucc 11, Int.ofNat 6, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 27, Int.ofNat 30, Int.negSucc 69, Int.negSucc 2, Int.negSucc 111, Int.negSucc 65, Int.negSucc 170, Int.negSucc 150,
    Int.negSucc 233, Int.negSucc 245, Int.negSucc 277, Int.negSucc 325, Int.negSucc 282, Int.negSucc 362, Int.negSucc 236, Int.negSucc 332,
    Int.negSucc 145, Int.negSucc 231, Int.negSucc 42, Int.negSucc 84, Int.ofNat 26, Int.ofNat 57, Int.ofNat 28, Int.ofNat 149,
    Int.negSucc 25, Int.ofNat 171, Int.negSucc 81, Int.ofNat 136, Int.negSucc 82, Int.ofNat 68, Int.negSucc 27, Int.negSucc 7,
    Int.ofNat 38, Int.negSucc 57, Int.ofNat 62, Int.negSucc 55, Int.ofNat 39, Int.negSucc 19, Int.ofNat 2, Int.ofNat 9,
    Int.negSucc 13, Int.ofNat 12, Int.negSucc 8, Int.ofNat 4, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc6_p9 : List (List Int) := [
  [
    Int.ofNat 17, Int.ofNat 33, Int.ofNat 64, Int.ofNat 113, Int.ofNat 146, Int.ofNat 264, Int.ofNat 271, Int.ofNat 461,
    Int.ofNat 413, Int.ofNat 662, Int.ofNat 541, Int.ofNat 810, Int.ofNat 612, Int.ofNat 841, Int.ofNat 595, Int.ofNat 716,
    Int.ofNat 482, Int.ofNat 449, Int.ofNat 307, Int.ofNat 124, Int.ofNat 136, Int.negSucc 137, Int.ofNat 30, Int.negSucc 241,
    Int.ofNat 0, Int.negSucc 192, Int.ofNat 2, Int.negSucc 76, Int.negSucc 14, Int.ofNat 16, Int.negSucc 45, Int.ofNat 54,
    Int.negSucc 56, Int.ofNat 48, Int.negSucc 34, Int.ofNat 18, Int.negSucc 4, Int.negSucc 6, Int.ofNat 11, Int.negSucc 12,
    Int.ofNat 9, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 69, Int.ofNat 167, Int.ofNat 112, Int.ofNat 106, Int.ofNat 36, Int.negSucc 9, Int.negSucc 83, Int.negSucc 164,
    Int.negSucc 231, Int.negSucc 328, Int.negSucc 382, Int.negSucc 460, Int.negSucc 500, Int.negSucc 516, Int.negSucc 549, Int.negSucc 465,
    Int.negSucc 506, Int.negSucc 315, Int.negSucc 381, Int.negSucc 119, Int.negSucc 216, Int.ofNat 37, Int.negSucc 71, Int.ofNat 94,
    Int.ofNat 16, Int.ofNat 56, Int.ofNat 50, Int.negSucc 11, Int.ofNat 57, Int.negSucc 47, Int.ofNat 50, Int.negSucc 41,
    Int.ofNat 29, Int.negSucc 15, Int.ofNat 3, Int.ofNat 4, Int.negSucc 9, Int.ofNat 10, Int.negSucc 9, Int.ofNat 6,
    Int.negSucc 3, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 118, Int.negSucc 397, Int.negSucc 224, Int.negSucc 378, Int.negSucc 185, Int.negSucc 340, Int.negSucc 121, Int.negSucc 283,
    Int.negSucc 33, Int.negSucc 208, Int.ofNat 69, Int.negSucc 121, Int.ofNat 171, Int.negSucc 32, Int.ofNat 250, Int.ofNat 42,
    Int.ofNat 281, Int.ofNat 91, Int.ofNat 253, Int.ofNat 109, Int.ofNat 175, Int.ofNat 102, Int.ofNat 77, Int.ofNat 85,
    Int.negSucc 2, Int.ofNat 68, Int.negSucc 40, Int.ofNat 52, Int.negSucc 41, Int.ofNat 33, Int.negSucc 22, Int.ofNat 11,
    Int.negSucc 2, Int.negSucc 4, Int.ofNat 8, Int.negSucc 9, Int.ofNat 8, Int.negSucc 6, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 92, Int.ofNat 400, Int.ofNat 185, Int.ofNat 411, Int.ofNat 184, Int.ofNat 428, Int.ofNat 178, Int.ofNat 442,
    Int.ofNat 162, Int.ofNat 437, Int.ofNat 132, Int.ofNat 400, Int.ofNat 85, Int.ofNat 318, Int.ofNat 27, Int.ofNat 194,
    Int.negSucc 30, Int.ofNat 50, Int.negSucc 69, Int.negSucc 76, Int.negSucc 76, Int.negSucc 146, Int.negSucc 53, Int.negSucc 147,
    Int.negSucc 17, Int.negSucc 100, Int.ofNat 6, Int.negSucc 46, Int.ofNat 9, Int.negSucc 10, Int.negSucc 0, Int.ofNat 4,
    Int.negSucc 7, Int.ofNat 8, Int.negSucc 8, Int.ofNat 6, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29, Int.negSucc 208, Int.negSucc 64, Int.negSucc 227, Int.negSucc 82, Int.negSucc 260, Int.negSucc 108, Int.negSucc 298,
    Int.negSucc 136, Int.negSucc 327, Int.negSucc 158, Int.negSucc 329, Int.negSucc 163, Int.negSucc 289, Int.negSucc 145, Int.negSucc 203,
    Int.negSucc 105, Int.negSucc 87, Int.negSucc 52, Int.ofNat 25, Int.negSucc 6, Int.ofNat 95, Int.ofNat 18, Int.ofNat 103,
    Int.ofNat 20, Int.ofNat 66, Int.ofNat 12, Int.ofNat 22, Int.ofNat 7, Int.negSucc 2, Int.ofNat 7, Int.negSucc 7,
    Int.ofNat 7, Int.negSucc 5, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 23, Int.negSucc 3, Int.negSucc 40, Int.ofNat 10, Int.negSucc 20, Int.ofNat 36, Int.ofNat 10, Int.ofNat 69,
    Int.ofNat 49, Int.ofNat 103, Int.ofNat 88, Int.ofNat 128, Int.ofNat 119, Int.ofNat 132, Int.ofNat 133, Int.ofNat 111,
    Int.ofNat 122, Int.ofNat 68, Int.ofNat 90, Int.ofNat 17, Int.ofNat 47, Int.negSucc 19, Int.ofNat 10, Int.negSucc 30,
    Int.negSucc 9, Int.negSucc 19, Int.negSucc 12, Int.negSucc 2, Int.negSucc 9, Int.ofNat 5, Int.negSucc 6, Int.ofNat 4,
    Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 44, Int.ofNat 119, Int.ofNat 85, Int.ofNat 113, Int.ofNat 71, Int.ofNat 99, Int.ofNat 49, Int.ofNat 79,
    Int.ofNat 19, Int.ofNat 53, Int.negSucc 15, Int.ofNat 23, Int.negSucc 49, Int.negSucc 5, Int.negSucc 75, Int.negSucc 26,
    Int.negSucc 84, Int.negSucc 37, Int.negSucc 75, Int.negSucc 36, Int.negSucc 51, Int.negSucc 27, Int.negSucc 23, Int.negSucc 16,
    Int.negSucc 3, Int.negSucc 9, Int.ofNat 5, Int.negSucc 6, Int.ofNat 5, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 41, Int.negSucc 136, Int.negSucc 81, Int.negSucc 134, Int.negSucc 74, Int.negSucc 129, Int.negSucc 62, Int.negSucc 119,
    Int.negSucc 44, Int.negSucc 103, Int.negSucc 21, Int.negSucc 79, Int.ofNat 3, Int.negSucc 48, Int.ofNat 26, Int.negSucc 14,
    Int.ofNat 42, Int.ofNat 16, Int.ofNat 46, Int.ofNat 35, Int.ofNat 38, Int.ofNat 39, Int.ofNat 23, Int.ofNat 31,
    Int.ofNat 9, Int.ofNat 17, Int.ofNat 0, Int.ofNat 7, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHB_ccc6_M : List (List Int) := st_LHB_ccc6_p0 ++ st_LHB_ccc6_p1 ++ st_LHB_ccc6_p2 ++ st_LHB_ccc6_p3 ++ st_LHB_ccc6_p4 ++ st_LHB_ccc6_p5 ++ st_LHB_ccc6_p6 ++ st_LHB_ccc6_p7 ++ st_LHB_ccc6_p8 ++ st_LHB_ccc6_p9
def st_LHB_ccc6 : List (List Int) × Nat := (st_LHB_ccc6_M, 196028009298145825)
private theorem cert_LHB_ccc6_s0 :
    bsCheckConv80Slice (bsPrepC2 false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 0 (st_LHB_ccc6).1 195497922283465167 = true := by decide +kernel
private theorem cert_LHB_ccc6_s1 :
    bsCheckConv80Slice (bsPrepC2 false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 16 (st_LHB_ccc6).1 5929174330790 = true := by decide +kernel
private theorem cert_LHB_ccc6_s2 :
    bsCheckConv80Slice (bsPrepC2 false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 32 (st_LHB_ccc6).1 53842362318 = true := by decide +kernel
private theorem cert_LHB_ccc6_s3 :
    bsCheckConv80Slice (bsPrepC2 false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 48 (st_LHB_ccc6).1 4825880038 = true := by decide +kernel
private theorem cert_LHB_ccc6_s4 :
    bsCheckConv80Slice (bsPrepC2 false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 64 (st_LHB_ccc6).1 426406 = true := by decide +kernel
private theorem cert_LHB_ccc6_sj :
    bsCheckConv80Join (bsPrepC2 false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) st_LHB_ccc6 195497922283465167 5929174330790 53842362318 4825880038 426406 = true := by decide +kernel

theorem cert_LHB_ccc6 :
    bTube2DEq (fStageC2Chunk false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      st_LHB_ccc6 = true :=
  cert_fStageC2Chunk_split5 false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs st_LHB_ccc6
    195497922283465167 5929174330790 53842362318 4825880038 426406 cert_LHB_ccc6_s0 cert_LHB_ccc6_s1 cert_LHB_ccc6_s2 cert_LHB_ccc6_s3 cert_LHB_ccc6_s4 cert_LHB_ccc6_sj

end TruthMines.UnconditionalPrimeGaps

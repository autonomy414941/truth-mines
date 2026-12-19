import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrHH_C2b1

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_HH_ccc6_p0 : List (List Int) := [
  [
    Int.ofNat 5613920756425, Int.negSucc 10608093947519, Int.ofNat 8913654028747, Int.negSucc 6577205058068, Int.ofNat 4142411100499, Int.negSucc 2081799389337, Int.ofNat 665089245238, Int.ofNat 77118748770,
    Int.negSucc 297479950947, Int.ofNat 226165014358, Int.negSucc 69684489200, Int.negSucc 47007970145, Int.ofNat 86153839228, Int.negSucc 67208022480, Int.ofNat 27803560150, Int.ofNat 3740521417,
    Int.negSucc 17445455532, Int.ofNat 17010600109, Int.negSucc 10688380630, Int.ofNat 4697675885, Int.negSucc 1313741722, Int.ofNat 119204115, Int.ofNat 57052587, Int.negSucc 9802989,
    Int.negSucc 5238307, Int.negSucc 4031157, Int.ofNat 4392595, Int.ofNat 1154345, Int.negSucc 1552727, Int.negSucc 1198899, Int.ofNat 849852, Int.ofNat 2557900,
    Int.negSucc 4100971, Int.ofNat 1914306, Int.ofNat 1180993, Int.negSucc 2454108, Int.ofNat 1758388, Int.negSucc 1066777, Int.ofNat 723523, Int.ofNat 19970,
    Int.negSucc 1405449, Int.ofNat 2369686, Int.negSucc 1493316, Int.negSucc 652082, Int.ofNat 2276018, Int.negSucc 1827256, Int.ofNat 14634, Int.ofNat 1544199,
    Int.negSucc 1465098, Int.ofNat 101287, Int.ofNat 820710, Int.negSucc 865143, Int.ofNat 80570, Int.ofNat 436250, Int.negSucc 376378, Int.ofNat 40701,
    Int.ofNat 237310, Int.negSucc 106897, Int.negSucc 4666, Int.ofNat 75714, Int.negSucc 37915, Int.negSucc 19570, Int.ofNat 7288, Int.negSucc 17819,
    Int.negSucc 7194, Int.ofNat 2774, Int.negSucc 1492, Int.ofNat 552, Int.ofNat 1081, Int.negSucc 10, Int.ofNat 447, Int.ofNat 614,
    Int.ofNat 433, Int.ofNat 388, Int.ofNat 241, Int.ofNat 106, Int.ofNat 65, Int.ofNat 16, Int.ofNat 9, Int.ofNat 1
],
  [
    Int.negSucc 1557901497975, Int.ofNat 2951037405290, Int.negSucc 2490110808001, Int.ofNat 1825238343097, Int.negSucc 1085336975030, Int.ofNat 404449391481, Int.ofNat 111177605419, Int.negSucc 407572121168,
    Int.ofNat 490974353811, Int.negSucc 416722952157, Int.ofNat 264009399861, Int.negSucc 107052292188, Int.negSucc 6060346267, Int.ofNat 60195446838, Int.negSucc 66241219043, Int.ofNat 46837766172,
    Int.negSucc 22849764685, Int.ofNat 6021375884, Int.ofNat 1327991897, Int.negSucc 2328357396, Int.ofNat 1067317593, Int.negSucc 24372208, Int.negSucc 221341377, Int.ofNat 63153140,
    Int.ofNat 66614651, Int.negSucc 54391473, Int.negSucc 5411668, Int.ofNat 25287068, Int.negSucc 5634820, Int.negSucc 11262526, Int.ofNat 6288045, Int.ofNat 7320508,
    Int.negSucc 11246020, Int.ofNat 4030031, Int.ofNat 3748058, Int.negSucc 5558605, Int.ofNat 3062235, Int.negSucc 1607638, Int.ofNat 1493491, Int.negSucc 296355,
    Int.negSucc 2670659, Int.ofNat 4868738, Int.negSucc 3144060, Int.negSucc 1283171, Int.ofNat 4618908, Int.negSucc 3700324, Int.ofNat 28271, Int.ofNat 3098634,
    Int.negSucc 2930176, Int.ofNat 202508, Int.ofNat 1629732, Int.negSucc 1718414, Int.ofNat 164905, Int.ofNat 858633, Int.negSucc 744415, Int.ofNat 86657,
    Int.ofNat 465338, Int.negSucc 210892, Int.negSucc 6067, Int.ofNat 147473, Int.negSucc 75373, Int.negSucc 38060, Int.ofNat 14215, Int.negSucc 36210,
    Int.negSucc 14003, Int.ofNat 6206, Int.negSucc 3947, Int.ofNat 1634, Int.ofNat 2301, Int.negSucc 512, Int.ofNat 1340, Int.ofNat 1013,
    Int.ofNat 886, Int.ofNat 845, Int.ofNat 400, Int.ofNat 269, Int.ofNat 97, Int.ofNat 47, Int.ofNat 13, Int.ofNat 5
],
  [
    Int.negSucc 9006216592718, Int.ofNat 17155691958422, Int.negSucc 14777962164374, Int.ofNat 11396143012722, Int.negSucc 7693035493237, Int.ofNat 4320431829536, Int.negSucc 1733964682684, Int.ofNat 111614127582,
    Int.ofNat 629376193356, Int.negSucc 740828524056, Int.ofNat 524073483241, Int.negSucc 229890404515, Int.ofNat 6843101666, Int.ofNat 98907963173, Int.negSucc 109716558503, Int.ofNat 73452083873,
    Int.negSucc 31216755143, Int.ofNat 3758998783, Int.ofNat 6485087889, Int.negSucc 6230181803, Int.ofNat 2879854532, Int.negSucc 481011060, Int.negSucc 250127604, Int.ofNat 124826537,
    Int.ofNat 64672930, Int.negSucc 72078019, Int.ofNat 314729, Int.ofNat 29882491, Int.negSucc 9462484, Int.negSucc 11790684, Int.ofNat 8223743, Int.ofNat 6725883,
    Int.negSucc 11916155, Int.ofNat 4673733, Int.ofNat 3696389, Int.negSucc 5778642, Int.ofNat 3146030, Int.negSucc 1541459, Int.ofNat 1485926, Int.negSucc 417343,
    Int.negSucc 2536994, Int.ofNat 4864755, Int.negSucc 3272457, Int.negSucc 1145397, Int.ofNat 4584379, Int.negSucc 3775726, Int.ofNat 131421, Int.ofNat 3054798,
    Int.negSucc 2968919, Int.ofNat 264754, Int.ofNat 1599165, Int.negSucc 1732828, Int.ofNat 198276, Int.ofNat 843193, Int.negSucc 750825, Int.ofNat 102110,
    Int.ofNat 459251, Int.negSucc 215192, Int.negSucc 1375, Int.ofNat 145537, Int.negSucc 77088, Int.negSucc 36898, Int.ofNat 14106, Int.negSucc 36615,
    Int.negSucc 13446, Int.ofNat 6476, Int.negSucc 4279, Int.ofNat 1889, Int.ofNat 2282, Int.negSucc 650, Int.ofNat 1492, Int.ofNat 929,
    Int.ofNat 903, Int.ofNat 854, Int.ofNat 372, Int.ofNat 284, Int.ofNat 85, Int.ofNat 51, Int.ofNat 11, Int.ofNat 5
],
  [
    Int.ofNat 4221546456153, Int.negSucc 7845234176059, Int.ofNat 6232950858234, Int.negSucc 4076478242539, Int.ofNat 1949713434147, Int.negSucc 320741582828, Int.negSucc 589464537959, Int.ofNat 829368940266,
    Int.negSucc 631283712118, Int.ofNat 276267334281, Int.ofNat 21585377417, Int.negSucc 167746787611, Int.ofNat 173550669966, Int.negSucc 104422429197, Int.ofNat 26774446143, Int.ofNat 22022661334,
    Int.negSucc 36470801666, Int.ofNat 29368455834, Int.negSucc 16154573954, Int.ofNat 6069969657, Int.negSucc 1231596087, Int.negSucc 89665787, Int.ofNat 104886508, Int.ofNat 6123548,
    Int.negSucc 3602605, Int.negSucc 18692833, Int.ofNat 9022346, Int.ofNat 6480698, Int.negSucc 4536239, Int.negSucc 3971184, Int.ofNat 3293118, Int.ofNat 5023112,
    Int.negSucc 9012334, Int.ofNat 4476033, Int.ofNat 2179557, Int.negSucc 4931591, Int.ofNat 3505733, Int.negSucc 2139955, Int.ofNat 1644739, Int.negSucc 309371,
    Int.negSucc 2532421, Int.ofNat 4769491, Int.negSucc 3318795, Int.negSucc 939159, Int.ofNat 4438437, Int.negSucc 3846280, Int.ofNat 328103, Int.ofNat 2940935,
    Int.negSucc 3032732, Int.ofNat 393484, Int.ofNat 1538659, Int.negSucc 1770537, Int.ofNat 267372, Int.ofNat 820352, Int.negSucc 772349, Int.ofNat 131454,
    Int.ofNat 454591, Int.negSucc 228005, Int.ofNat 6395, Int.ofNat 145467, Int.negSucc 81824, Int.negSucc 34780, Int.ofNat 13674, Int.negSucc 36567,
    Int.negSucc 12534, Int.ofNat 5692, Int.negSucc 3217, Int.ofNat 1447, Int.ofNat 2046, Int.negSucc 96, Int.ofNat 1010, Int.ofNat 1174,
    Int.ofNat 869, Int.ofNat 770, Int.ofNat 453, Int.ofNat 214, Int.ofNat 118, Int.ofNat 33, Int.ofNat 17, Int.ofNat 3
],
  [
    Int.ofNat 7871810732041, Int.negSucc 14937896459440, Int.ofNat 12726996780125, Int.negSucc 9653922900608, Int.ofNat 6405357551712, Int.negSucc 3586667358467, Int.ofNat 1557354109258, Int.negSucc 382229438948,
    Int.negSucc 104696272031, Int.ofNat 174137856503, Int.negSucc 78825293254, Int.negSucc 18882162220, Int.ofNat 57575751137, Int.negSucc 44689482676, Int.ofNat 12716550304, Int.ofNat 12182921362,
    Int.negSucc 21063593417, Int.ofNat 17933567439, Int.negSucc 10664633917, Int.ofNat 4682646976, Int.negSucc 1519315204, Int.ofNat 381646118, Int.negSucc 91196858, Int.ofNat 2188017,
    Int.ofNat 39204578, Int.negSucc 31399852, Int.negSucc 100131, Int.ofNat 14399708, Int.negSucc 4163826, Int.negSucc 7505809, Int.ofNat 4905953, Int.ofNat 5707832,
    Int.negSucc 10099952, Int.ofNat 4839724, Int.ofNat 2301436, Int.negSucc 4995003, Int.ofNat 3384346, Int.negSucc 2061045, Int.ofNat 1806041, Int.negSucc 624263,
    Int.negSucc 2291881, Int.ofNat 4790345, Int.negSucc 3578979, Int.negSucc 652137, Int.ofNat 4340117, Int.negSucc 3983022, Int.ofNat 556927, Int.ofNat 2816377,
    Int.negSucc 3099261, Int.ofNat 538438, Int.ofNat 1452447, Int.negSucc 1793594, Int.ofNat 347651, Int.ofNat 776441, Int.negSucc 783767, Int.ofNat 169620,
    Int.ofNat 437180, Int.negSucc 237599, Int.ofNat 18554, Int.ofNat 140190, Int.negSucc 85928, Int.negSucc 31635, Int.ofNat 13176, Int.negSucc 37323,
    Int.negSucc 11301, Int.ofNat 6182, Int.negSucc 3730, Int.ofNat 1800, Int.ofNat 2076, Int.negSucc 341, Int.ofNat 1237, Int.ofNat 1076,
    Int.ofNat 867, Int.ofNat 791, Int.ofNat 405, Int.ofNat 230, Int.ofNat 100, Int.ofNat 36, Int.ofNat 14, Int.ofNat 3
],
  [
    Int.negSucc 4330823842618, Int.ofNat 8113590431526, Int.negSucc 6612105128310, Int.ofNat 4535510780780, Int.negSucc 2369312314793, Int.ofNat 551480479200, Int.ofNat 648841026704, Int.negSucc 1178652343236,
    Int.ofNat 1168428462031, Int.negSucc 846038499019, Int.ofNat 439978168524, Int.negSucc 109791582884, Int.negSucc 78256580160, Int.ofNat 134946940827, Int.negSucc 110836697349, Int.ofNat 59744539111,
    Int.negSucc 16959182510, Int.negSucc 5175405534, Int.ofNat 10107105603, Int.negSucc 6798649157, Int.ofNat 2448129892, Int.negSucc 79599377, Int.negSucc 399513480, Int.ofNat 128694615,
    Int.ofNat 87611396, Int.negSucc 79223563, Int.negSucc 3633891, Int.ofNat 33468927, Int.negSucc 9260966, Int.negSucc 13846266, Int.ofNat 9848351, Int.ofNat 6402568,
    Int.negSucc 12688648, Int.ofNat 5777529, Int.ofNat 2871343, Int.negSucc 5447839, Int.ofNat 3137724, Int.negSucc 1714632, Int.ofNat 1955575, Int.negSucc 1135348,
    Int.negSucc 1902480, Int.ofNat 4829283, Int.negSucc 3949919, Int.negSucc 278778, Int.ofNat 4224152, Int.negSucc 4152688, Int.ofNat 835505, Int.ofNat 2654669,
    Int.negSucc 3165972, Int.ofNat 713189, Int.ofNat 1334301, Int.negSucc 1807709, Int.ofNat 445721, Int.ofNat 711892, Int.negSucc 789370, Int.ofNat 218204,
    Int.ofNat 409067, Int.negSucc 246403, Int.ofNat 35286, Int.ofNat 130960, Int.negSucc 90440, Int.negSucc 26735, Int.ofNat 11853, Int.negSucc 38389,
    Int.negSucc 9272, Int.ofNat 6621, Int.negSucc 4583, Int.ofNat 2506, Int.ofNat 2007, Int.negSucc 711, Int.ofNat 1644, Int.ofNat 865,
    Int.ofNat 895, Int.ofNat 825, Int.ofNat 323, Int.ofNat 270, Int.ofNat 66, Int.ofNat 47, Int.ofNat 8, Int.ofNat 5
],
  [
    Int.negSucc 5919794571683, Int.ofNat 11415829552758, Int.negSucc 10209424574480, Int.ofNat 8404435920095, Int.negSucc 6272369590361, Int.ofNat 4121118165281, Int.negSucc 2232503156338, Int.ofNat 803749764665,
    Int.ofNat 88678313284, Int.negSucc 490002062846, Int.ofNat 532997498370, Int.negSucc 383224446376, Int.ofNat 185585103430, Int.negSucc 31105323784, Int.negSucc 48649913390, Int.ofNat 65149420894,
    Int.negSucc 47836460921, Int.ofNat 23442106283, Int.negSucc 6327619863, Int.negSucc 932310869, Int.ofNat 1899171099, Int.negSucc 818977554, Int.ofNat 5443617, Int.ofNat 139037757,
    Int.negSucc 13507048, Int.negSucc 52919138, Int.ofNat 23121423, Int.ofNat 13926436, Int.negSucc 12642735, Int.negSucc 4569662, Int.ofNat 8089724, Int.ofNat 2570108,
    Int.negSucc 10304558, Int.ofNat 6906653, Int.ofNat 847156, Int.negSucc 4860564, Int.ofNat 3742882, Int.negSucc 2237981, Int.ofNat 2021734, Int.negSucc 1185554,
    Int.negSucc 1588365, Int.ofNat 4586842, Int.negSucc 4156557, Int.ofNat 231795, Int.ofNat 3899791, Int.negSucc 4290932, Int.ofNat 1238949, Int.ofNat 2389431,
    Int.negSucc 3249066, Int.ofNat 961261, Int.ofNat 1182479, Int.negSucc 1843643, Int.ofNat 575477, Int.ofNat 644626, Int.negSucc 809688, Int.ofNat 275266,
    Int.ofNat 386038, Int.negSucc 262910, Int.ofNat 51994, Int.ofNat 125139, Int.negSucc 97066, Int.negSucc 22138, Int.ofNat 10565, Int.negSucc 38472,
    Int.negSucc 7310, Int.ofNat 5939, Int.negSucc 3809, Int.ofNat 2369, Int.ofNat 1676, Int.negSucc 261, Int.ofNat 1321, Int.ofNat 1011,
    Int.ofNat 884, Int.ofNat 738, Int.ofNat 373, Int.ofNat 211, Int.ofNat 86, Int.ofNat 33, Int.ofNat 11, Int.ofNat 3
],
  [
    Int.ofNat 6246184940183, Int.negSucc 11615913382189, Int.ofNat 9243043481725, Int.negSucc 6042873670158, Int.ofNat 2842902659001, Int.negSucc 336854585207, Int.negSucc 1120681386495, Int.ofNat 1560175332240,
    Int.negSucc 1291856393098, Int.ofNat 722608299179, Int.negSucc 187705576769, Int.negSucc 138183064328, Int.ofNat 238160596702, Int.negSucc 190134924278, Int.ofNat 91969874702, Int.negSucc 11439013497,
    Int.negSucc 27542600681, Int.ofNat 32458147845, Int.negSucc 21682552916, Int.ofNat 9738721650, Int.negSucc 2608213618, Int.ofNat 47804581, Int.ofNat 260796587, Int.negSucc 66535251,
    Int.negSucc 16668624, Int.ofNat 1700187, Int.ofNat 8987631, Int.negSucc 709860, Int.negSucc 2290309, Int.negSucc 2841082, Int.ofNat 3733509, Int.ofNat 3042922,
    Int.negSucc 8521269, Int.ofNat 6283356, Int.negSucc 175328, Int.negSucc 3783874, Int.ofNat 3569588, Int.negSucc 2627992, Int.ofNat 2435082, Int.negSucc 1499071,
    Int.negSucc 1279266, Int.ofNat 4437197, Int.negSucc 4394479, Int.ofNat 743382, Int.ofNat 3537505, Int.negSucc 4384045, Int.ofNat 1656583, Int.ofNat 2053296,
    Int.negSucc 3284472, Int.ofNat 1230857, Int.ofNat 974917, Int.negSucc 1849634, Int.ofNat 724138, Int.ofNat 544036, Int.negSucc 817576, Int.ofNat 345723,
    Int.ofNat 346923, Int.negSucc 277649, Int.ofNat 75243, Int.ofNat 114083, Int.negSucc 104158, Int.negSucc 15424, Int.ofNat 8612, Int.negSucc 38926,
    Int.negSucc 4855, Int.ofNat 5591, Int.negSucc 3546, Int.ofNat 2428, Int.ofNat 1502, Int.negSucc 100, Int.ofNat 1208, Int.ofNat 1088,
    Int.ofNat 847, Int.ofNat 699, Int.ofNat 377, Int.ofNat 178, Int.ofNat 91, Int.ofNat 23, Int.ofNat 13, Int.ofNat 1
]
]

private def st_HH_ccc6_p1 : List (List Int) := [
  [
    Int.ofNat 4555924004215, Int.negSucc 8817186831572, Int.ofNat 7981407428210, Int.negSucc 6737574438182, Int.ofNat 5272447751636, Int.negSucc 3784929691377, Int.ofNat 2445877363294, Int.negSucc 1369637966901,
    Int.ofNat 603069273737, Int.negSucc 131947976208, Int.negSucc 100306884308, Int.ofNat 169149359039, Int.negSucc 147840550643, Int.ofNat 93469534392, Int.negSucc 41463030033, Int.ofNat 7220880948,
    Int.ofNat 8012179079, Int.negSucc 10141934430, Int.ofNat 6448923468, Int.negSucc 2214427325, Int.negSucc 232663464, Int.ofNat 826861364, Int.negSucc 480735162, Int.ofNat 45165094,
    Int.ofNat 123045962, Int.negSucc 75656544, Int.negSucc 9498347, Int.ofNat 33646183, Int.negSucc 8429540, Int.negSucc 14511307, Int.ofNat 11632853, Int.ofNat 4323661,
    Int.negSucc 12480435, Int.ofNat 7614080, Int.ofNat 686803, Int.negSucc 4377968, Int.ofNat 3090357, Int.negSucc 1981778, Int.ofNat 2548563, Int.negSucc 2260574,
    Int.negSucc 547725, Int.ofNat 4279921, Int.negSucc 4838689, Int.ofNat 1382132, Int.ofNat 3173041, Int.negSucc 4504924, Int.ofNat 2088197, Int.ofNat 1687279,
    Int.negSucc 3278785, Int.ofNat 1490529, Int.ofNat 733453, Int.negSucc 1811172, Int.ofNat 864637, Int.ofNat 416886, Int.negSucc 798148, Int.ofNat 415591,
    Int.ofNat 290323, Int.negSucc 281461, Int.ofNat 100530, Int.ofNat 95460, Int.negSucc 108023, Int.negSucc 7788, Int.ofNat 5660, Int.negSucc 39485,
    Int.negSucc 1972, Int.ofNat 6035, Int.negSucc 4661, Int.ofNat 3323, Int.ofNat 1439, Int.negSucc 624, Int.ofNat 1778, Int.ofNat 799,
    Int.ofNat 869, Int.ofNat 747, Int.ofNat 260, Int.ofNat 231, Int.ofNat 46, Int.ofNat 38, Int.ofNat 4, Int.ofNat 3
],
  [
    Int.negSucc 5848942550867, Int.ofNat 11029372600290, Int.negSucc 9186052225595, Int.ofNat 6601093015527, Int.negSucc 3839495508124, Int.ofNat 1427548806113, Int.ofNat 286285262205, Int.negSucc 1194303572852,
    Int.ofNat 1406090279763, Int.negSucc 1162551569999, Int.ofNat 730366612486, Int.negSucc 317985752367, Int.ofNat 36392155461, Int.ofNat 95138202742, Int.negSucc 115126924807, Int.ofNat 80081843699,
    Int.negSucc 35692292037, Int.ofNat 5386715232, Int.ofNat 6883281282, Int.negSucc 7351889074, Int.ofNat 3752117533, Int.negSucc 785674690, Int.negSucc 335470594, Int.ofNat 292347466,
    Int.negSucc 10718747, Int.negSucc 88818575, Int.ofNat 36594578, Int.ofNat 19358272, Int.negSucc 19375700, Int.negSucc 4559181, Int.ofNat 12434631, Int.negSucc 911774,
    Int.negSucc 10313187, Int.ofNat 9261219, Int.negSucc 1529799, Int.negSucc 3718642, Int.ofNat 3524795, Int.negSucc 2294852, Int.ofNat 2556128, Int.negSucc 2472126,
    Int.ofNat 68537, Int.ofNat 3775663, Int.negSucc 5007989, Int.ofNat 2107825, Int.ofNat 2549198, Int.negSucc 4502211, Int.ofNat 2597544, Int.ofNat 1186870,
    Int.negSucc 3226621, Int.ofNat 1796606, Int.ofNat 439773, Int.negSucc 1762046, Int.ofNat 1025118, Int.ofNat 275082, Int.negSucc 778762, Int.ofNat 491044,
    Int.ofNat 231743, Int.negSucc 287970, Int.ofNat 126503, Int.ofNat 77754, Int.negSucc 113073, Int.ofNat 524, Int.ofNat 2023, Int.negSucc 39122,
    Int.ofNat 1379, Int.ofNat 4912, Int.negSucc 4185, Int.ofNat 3598, Int.ofNat 922, Int.negSucc 267, Int.ofNat 1657, Int.ofNat 803,
    Int.ofNat 890, Int.ofNat 664, Int.ofNat 270, Int.ofNat 196, Int.ofNat 46, Int.ofNat 31, Int.ofNat 4, Int.ofNat 3
],
  [
    Int.negSucc 1723657750952, Int.ofNat 3594915007583, Int.negSucc 3943111945741, Int.ofNat 4256586522151, Int.negSucc 4278696538004, Int.ofNat 3858616766436, Int.negSucc 3021792458322, Int.ofNat 1952888406628,
    Int.negSucc 907791302069, Int.ofNat 104942324267, Int.ofNat 350492140284, Int.negSucc 480953678696, Int.ofNat 395759867623, Int.negSucc 226525355596, Int.ofNat 73452115417, Int.ofNat 17508720372,
    Int.negSucc 47185452308, Int.ofNat 39973108100, Int.negSucc 21528909536, Int.ofNat 7008371306, Int.negSucc 278821505, Int.negSucc 1064874394, Int.ofNat 494075094, Int.ofNat 24054623,
    Int.negSucc 102520782, Int.ofNat 11291590, Int.ofNat 30477158, Int.negSucc 11093961, Int.negSucc 6819182, Int.ofNat 2198100, Int.ofNat 5764819, Int.negSucc 2126179,
    Int.negSucc 6584459, Int.ofNat 8550670, Int.negSucc 3478501, Int.negSucc 2084930, Int.ofNat 3382134, Int.negSucc 2732830, Int.ofNat 2803861, Int.negSucc 2698687,
    Int.ofNat 635185, Int.ofNat 3187633, Int.negSucc 5038059, Int.ofNat 2821507, Int.ofNat 1787003, Int.negSucc 4362793, Int.ofNat 3095407, Int.ofNat 586276,
    Int.negSucc 3080480, Int.ofNat 2097989, Int.ofNat 91983, Int.negSucc 1664972, Int.ofNat 1182760, Int.ofNat 108804, Int.negSucc 739003, Int.ofNat 565563,
    Int.ofNat 162429, Int.negSucc 288469, Int.ofNat 152932, Int.ofNat 56684, Int.negSucc 116305, Int.ofNat 8957, Int.negSucc 2340, Int.negSucc 37594,
    Int.ofNat 4258, Int.ofNat 3635, Int.negSucc 3171, Int.ofNat 3333, Int.ofNat 600, Int.ofNat 209, Int.ofNat 1310, Int.ofNat 978,
    Int.ofNat 834, Int.ofNat 574, Int.ofNat 309, Int.ofNat 130, Int.ofNat 67, Int.ofNat 14, Int.ofNat 9, Int.ofNat 0
],
  [
    Int.ofNat 5913257471402, Int.negSucc 11120556184380, Int.ofNat 9185214362775, Int.negSucc 6503823410633, Int.ofNat 3695007577323, Int.negSucc 1314618429433, Int.negSucc 297438703099, Int.ofNat 1074134723451,
    Int.negSucc 1176408454865, Int.ofNat 882747411226, Int.negSucc 468859477196, Int.ofNat 124551659129, Int.ofNat 72029649668, Int.negSucc 131617846530, Int.ofNat 108427667812, Int.negSucc 58564971834,
    Int.ofNat 17268144705, Int.ofNat 4080377037, Int.negSucc 9311307396, Int.ofNat 6869476337, Int.negSucc 3159305825, Int.ofNat 826528318, Int.ofNat 35337168, Int.negSucc 151129152,
    Int.ofNat 76122378, Int.negSucc 15059205, Int.negSucc 9846992, Int.ofNat 12497430, Int.negSucc 2500616, Int.negSucc 8009051, Int.ofNat 8745770, Int.negSucc 180727,
    Int.negSucc 7996243, Int.ofNat 8266800, Int.negSucc 3182432, Int.negSucc 1488786, Int.ofNat 2473674, Int.negSucc 2244638, Int.ofNat 2975043, Int.negSucc 3324561,
    Int.ofNat 1430460, Int.ofNat 2620824, Int.negSucc 5096290, Int.ofNat 3496849, Int.ofNat 1004127, Int.negSucc 4106161, Int.ofNat 3500304, Int.negSucc 62048,
    Int.negSucc 2804252, Int.ofNat 2337409, Int.negSucc 303465, Int.negSucc 1483079, Int.ofNat 1312908, Int.negSucc 93546, Int.negSucc 656657, Int.ofNat 634736,
    Int.ofNat 69999, Int.negSucc 273448, Int.ofNat 181712, Int.ofNat 26426, Int.negSucc 115720, Int.ofNat 18900, Int.negSucc 7713, Int.negSucc 36512,
    Int.ofNat 7719, Int.ofNat 3217, Int.negSucc 3818, Int.ofNat 4035, Int.ofNat 436, Int.negSucc 112, Int.ofNat 1733, Int.ofNat 753,
    Int.ofNat 825, Int.ofNat 596, Int.ofNat 209, Int.ofNat 164, Int.ofNat 32, Int.ofNat 23, Int.ofNat 3, Int.ofNat 1
],
  [
    Int.ofNat 575403275677, Int.negSucc 1357261969938, Int.ofNat 1884045720819, Int.negSucc 2496096627869, Int.ofNat 2922130933328, Int.negSucc 2971327578114, Int.ofNat 2605229249786, Int.negSucc 1936339203221,
    Int.ofNat 1163506751849, Int.negSucc 482817477132, Int.ofNat 17585255632, Int.ofNat 206481995982, Int.negSucc 241505937527, Int.ofNat 173734513862, Int.negSucc 81522461447, Int.ofNat 11887070261,
    Int.ofNat 21485839783, Int.negSucc 26515296644, Int.ofNat 18076568290, Int.negSucc 7971741616, Int.ofNat 1589123673, Int.ofNat 724807480, Int.negSucc 754220423, Int.ofNat 208141143,
    Int.ofNat 104358899, Int.negSucc 112357973, Int.ofNat 17400663, Int.ofNat 32215874, Int.negSucc 18870255, Int.negSucc 9019287, Int.ofNat 15946659, Int.negSucc 3556169,
    Int.negSucc 8939378, Int.ofNat 9935658, Int.negSucc 3759857, Int.negSucc 1467476, Int.ofNat 2155961, Int.negSucc 1585570, Int.ofNat 2633245, Int.negSucc 3737641,
    Int.ofNat 2421766, Int.ofNat 1741960, Int.negSucc 4996185, Int.ofNat 4213731, Int.ofNat 75319, Int.negSucc 3717770, Int.ofNat 3852691, Int.negSucc 760065,
    Int.negSucc 2425540, Int.ofNat 2516533, Int.negSucc 711958, Int.negSucc 1241150, Int.ofNat 1399841, Int.negSucc 299572, Int.negSucc 541849, Int.ofNat 680967,
    Int.negSucc 27137, Int.negSucc 244005, Int.ofNat 203150, Int.negSucc 6789, Int.negSucc 109952, Int.ofNat 27645, Int.negSucc 14628, Int.negSucc 33469,
    Int.ofNat 11049, Int.ofNat 1711, Int.negSucc 3564, Int.ofNat 4506, Int.negSucc 44, Int.negSucc 1, Int.ofNat 1897, Int.ofNat 581,
    Int.ofNat 857, Int.ofNat 546, Int.ofNat 159, Int.ofNat 170, Int.ofNat 9, Int.ofNat 28, Int.negSucc 1, Int.ofNat 2
],
  [
    Int.negSucc 4508945856350, Int.ofNat 8614148373486, Int.negSucc 7479536476426, Int.ofNat 5824858019013, Int.negSucc 3943269461733, Int.ofNat 2140175125992, Int.negSucc 664407492431, Int.negSucc 340486983449,
    Int.ofNat 852634609036, Int.negSucc 954195954075, Int.ofNat 788862709447, Int.negSucc 510849738458, Int.ofNat 242578591095, Int.negSucc 52669983769, Int.negSucc 43383469373, Int.ofNat 66186478586,
    Int.negSucc 49890790094, Int.ofNat 24076843208, Int.negSucc 5199275736, Int.negSucc 2903611175, Int.ofNat 3577284401, Int.negSucc 1625714719, Int.ofNat 60220460, Int.ofNat 379904243,
    Int.negSucc 187431712, Int.negSucc 37729795, Int.ofNat 79264127, Int.negSucc 18537466, Int.negSucc 21750369, Int.ofNat 12516339, Int.ofNat 8717083, Int.negSucc 11033763,
    Int.negSucc 1526874, Int.ofNat 9882075, Int.negSucc 7496964, Int.ofNat 693286, Int.ofNat 2494067, Int.negSucc 2199048, Int.ofNat 2327990, Int.negSucc 3342602,
    Int.ofNat 3002372, Int.ofNat 495414, Int.negSucc 4341035, Int.ofNat 4783187, Int.negSucc 1115579, Int.negSucc 3036035, Int.ofNat 4125725, Int.negSucc 1565500,
    Int.negSucc 1912568, Int.ofNat 2652409, Int.negSucc 1147722, Int.negSucc 954912, Int.ofNat 1463036, Int.negSucc 504215, Int.negSucc 415465, Int.ofNat 712940,
    Int.negSucc 119514, Int.negSucc 211883, Int.ofNat 218541, Int.negSucc 36709, Int.negSucc 103278, Int.ofNat 34745, Int.negSucc 21051, Int.negSucc 29057,
    Int.ofNat 13638, Int.negSucc 718, Int.negSucc 1794, Int.ofNat 4014, Int.negSucc 610, Int.ofNat 827, Int.ofNat 1356, Int.ofNat 777,
    Int.ofNat 819, Int.ofNat 401, Int.ofNat 228, Int.ofNat 87, Int.ofNat 38, Int.ofNat 9, Int.ofNat 4, Int.ofNat 0
],
  [
    Int.ofNat 999831827430, Int.negSucc 1593830795164, Int.ofNat 518548669412, Int.ofNat 857451131929, Int.negSucc 2085965039607, Int.ofNat 2808935515653, Int.negSucc 2877547483288, Int.ofNat 2376116024999,
    Int.negSucc 1552934979520, Int.ofNat 700834038884, Int.negSucc 45423443303, Int.negSucc 314978127947, Int.ofNat 405417653074, Int.negSucc 324811288056, Int.ofNat 184396787025, Int.negSucc 63343513219,
    Int.negSucc 5957566111, Int.ofNat 27871116110, Int.negSucc 23060042252, Int.ofNat 11080495281, Int.negSucc 2440429632, Int.negSucc 849080536, Int.ofNat 927429557, Int.negSucc 225169390,
    Int.negSucc 130838056, Int.ofNat 107831895, Int.negSucc 1348145, Int.negSucc 31886738, Int.ofNat 11811007, Int.ofNat 3626021, Int.negSucc 373949, Int.negSucc 4534999,
    Int.ofNat 647524, Int.ofNat 5473295, Int.negSucc 6568494, Int.ofNat 2773608, Int.ofNat 537558, Int.negSucc 1634924, Int.ofNat 2515302, Int.negSucc 3627080,
    Int.ofNat 3534932, Int.negSucc 410365, Int.negSucc 3660333, Int.ofNat 5008078, Int.negSucc 2136272, Int.negSucc 2156154, Int.ofNat 4096638, Int.negSucc 2305265,
    Int.negSucc 1209905, Int.ofNat 2607187, Int.negSucc 1577060, Int.negSucc 550733, Int.ofNat 1440675, Int.negSucc 723246, Int.negSucc 228937, Int.ofNat 714307,
    Int.negSucc 229411, Int.negSucc 154808, Int.ofNat 228711, Int.negSucc 75691, Int.negSucc 88928, Int.ofNat 41273, Int.negSucc 28728, Int.negSucc 23698,
    Int.ofNat 15503, Int.negSucc 2049, Int.negSucc 1260, Int.ofNat 3888, Int.negSucc 632, Int.ofNat 806, Int.ofNat 1443, Int.ofNat 724,
    Int.ofNat 740, Int.ofNat 393, Int.ofNat 170, Int.ofNat 86, Int.ofNat 25, Int.ofNat 8, Int.ofNat 2, Int.ofNat 0
],
  [
    Int.ofNat 3428422262266, Int.negSucc 6628318721351, Int.ofNat 5960425706672, Int.negSucc 4913728639325, Int.ofNat 3605272198326, Int.negSucc 2208653712972, Int.ofNat 926290231715, Int.ofNat 62225095408,
    Int.negSucc 653723912335, Int.ofNat 850138730123, Int.negSucc 747322983608, Int.ofNat 490101583450, Int.negSucc 216312585468, Int.ofNat 15349778289, Int.ofNat 84412453280, Int.negSucc 101489594481,
    Int.ofNat 74453321720, Int.negSucc 38106064963, Int.ofNat 11720470406, Int.ofNat 608858417, Int.negSucc 3200838153, Int.ofNat 1889489677, Int.negSucc 357929560, Int.negSucc 264271772,
    Int.ofNat 235395490, Int.negSucc 52635732, Int.negSucc 40831254, Int.ofNat 38792920, Int.negSucc 6958839, Int.negSucc 12964433, Int.ofNat 14203986, Int.negSucc 5518299,
    Int.negSucc 3605255, Int.ofNat 6998648, Int.negSucc 5257028, Int.ofNat 1835017, Int.negSucc 169929, Int.negSucc 141767, Int.ofNat 1497923, Int.negSucc 3612394,
    Int.ofNat 4397597, Int.negSucc 1648775, Int.negSucc 2831103, Int.ofNat 5160705, Int.negSucc 3141613, Int.negSucc 1175145, Int.ofNat 3879764, Int.negSucc 2938177,
    Int.negSucc 425778, Int.ofNat 2403012, Int.negSucc 1924587, Int.negSucc 97534, Int.ofNat 1323153, Int.negSucc 900719, Int.negSucc 13755, Int.ofNat 668318,
    Int.negSucc 326931, Int.negSucc 81058, Int.ofNat 222381, Int.negSucc 112644, Int.negSucc 68235, Int.ofNat 44050, Int.negSucc 35888, Int.negSucc 17496,
    Int.ofNat 17042, Int.negSucc 3524, Int.negSucc 1066, Int.ofNat 4298, Int.negSucc 962, Int.ofNat 748, Int.ofNat 1764, Int.ofNat 434,
    Int.ofNat 768, Int.ofNat 369, Int.ofNat 83, Int.ofNat 122, Int.negSucc 11, Int.ofNat 21, Int.negSucc 3, Int.ofNat 2
]
]

private def st_HH_ccc6_p2 : List (List Int) := [
  [
    Int.negSucc 1770573560651, Int.ofNat 3115494716888, Int.negSucc 1980167278209, Int.ofNat 501614787100, Int.ofNat 876069215914, Int.negSucc 1797894549498, Int.ofNat 2110782268443, Int.negSucc 1881244912042,
    Int.ofNat 1325532115845, Int.negSucc 697970468718, Int.ofNat 192909565983, Int.ofNat 102893066724, Int.negSucc 202282617903, Int.ofNat 174861234865, Int.negSucc 98807959010, Int.ofNat 29124849549,
    Int.ofNat 11215224761, Int.negSucc 23415632812, Int.ofNat 19263200808, Int.negSucc 10350134149, Int.ofNat 3302656075, Int.ofNat 130731306, Int.negSucc 889142500, Int.ofNat 512423426,
    Int.negSucc 48984433, Int.negSucc 133703381, Int.ofNat 94218762, Int.negSucc 3970672, Int.negSucc 34243315, Int.ofNat 17857318, Int.ofNat 9264040, Int.negSucc 16497443,
    Int.ofNat 5153858, Int.ofNat 6569165, Int.negSucc 8592230, Int.ofNat 3757535, Int.ofNat 83241, Int.negSucc 447926, Int.ofNat 682335, Int.negSucc 2561579,
    Int.ofNat 4481677, Int.negSucc 3028922, Int.negSucc 1385104, Int.ofNat 4894467, Int.negSucc 4165009, Int.ofNat 69162, Int.ofNat 3416898, Int.negSucc 3490060,
    Int.ofNat 451908, Int.ofNat 2055873, Int.negSucc 2191731, Int.ofNat 378504, Int.ofNat 1129933, Int.negSucc 1026684, Int.ofNat 206753, Int.ofNat 582313,
    Int.negSucc 400521, Int.negSucc 2603, Int.ofNat 200518, Int.negSucc 141838, Int.negSucc 44441, Int.ofNat 42777, Int.negSucc 42497, Int.negSucc 8811,
    Int.ofNat 16987, Int.negSucc 6252, Int.ofNat 1350, Int.ofNat 3358, Int.negSucc 1394, Int.ofNat 1632, Int.ofNat 1173, Int.ofNat 591,
    Int.ofNat 734, Int.ofNat 218, Int.ofNat 149, Int.ofNat 52, Int.ofNat 12, Int.ofNat 8, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2293194778081, Int.ofNat 4508357564614, Int.negSucc 4263652229241, Int.ofNat 3831326878560, Int.negSucc 3206107000050, Int.ofNat 2423454530576, Int.negSucc 1567422885633, Int.ofNat 754195134334,
    Int.negSucc 97433485328, Int.negSucc 328571177675, Int.ofNat 510842017032, Int.negSucc 495489596927, Int.ofNat 364141215044, Int.negSucc 201429199473, Int.ofNat 68294827578, Int.ofNat 9309471444,
    Int.negSucc 35590072626, Int.ofNat 30582985471, Int.negSucc 15349560002, Int.ofNat 3121424061, Int.ofNat 2138800963, Int.negSucc 2330192754, Int.ofNat 827120079, Int.ofNat 226079807,
    Int.negSucc 392694221, Int.ofNat 137826980, Int.ofNat 62295030, Int.negSucc 77358018, Int.ofNat 11879905, Int.ofNat 22972135, Int.negSucc 10608362, Int.negSucc 9982429,
    Int.ofNat 11330602, Int.ofNat 61865, Int.negSucc 7691249, Int.ofNat 6068030, Int.negSucc 1543860, Int.negSucc 117922, Int.ofNat 328878, Int.negSucc 1775224,
    Int.ofNat 4196697, Int.negSucc 3998683, Int.ofNat 167065, Int.ofNat 4139076, Int.negSucc 4849312, Int.ofNat 1402361, Int.ofNat 2608073, Int.negSucc 3795074,
    Int.ofNat 1375044, Int.ofNat 1504741, Int.negSucc 2319110, Int.ofNat 871540, Int.ofNat 837892, Int.negSucc 1086925, Int.ofNat 433326, Int.ofNat 451538,
    Int.negSucc 449554, Int.ofNat 82701, Int.ofNat 162681, Int.negSucc 163819, Int.negSucc 17197, Int.ofNat 36560, Int.negSucc 46068, Int.negSucc 97,
    Int.ofNat 15018, Int.negSucc 7344, Int.ofNat 2945, Int.ofNat 2278, Int.negSucc 1192, Int.ofNat 1964, Int.ofNat 827, Int.ofNat 725,
    Int.ofNat 607, Int.ofNat 159, Int.ofNat 160, Int.ofNat 9, Int.ofNat 27, Int.negSucc 3, Int.ofNat 3, Int.negSucc 0
],
  [
    Int.ofNat 1544949765644, Int.negSucc 2833698210157, Int.ofNat 2121985979748, Int.negSucc 1112462753097, Int.ofNat 26331997861, Int.ofNat 907059278679, Int.negSucc 1510530522410, Int.ofNat 1705692159102,
    Int.negSucc 1528427390798, Int.ofNat 1106189328139, Int.negSucc 605996986259, Int.ofNat 175030379336, Int.ofNat 101887889654, Int.negSucc 213385890838, Int.ofNat 202767031854, Int.negSucc 134078719075,
    Int.ofNat 61328597476, Int.negSucc 12916192146, Int.negSucc 7288831503, Int.ofNat 9088444592, Int.negSucc 4333924934, Int.ofNat 326283555, Int.ofNat 994193947, Int.negSucc 649581334,
    Int.ofNat 55023029, Int.ofNat 167821352, Int.negSucc 99061533, Int.negSucc 4706538, Int.ofNat 30509717, Int.negSucc 10017084, Int.negSucc 3367404, Int.negSucc 1027763,
    Int.ofNat 5978881, Int.negSucc 2713842, Int.negSucc 3379293, Int.ofNat 5227122, Int.negSucc 3208063, Int.ofNat 1453316, Int.negSucc 450630, Int.negSucc 1218436,
    Int.ofNat 3845953, Int.negSucc 4545659, Int.ofNat 1582687, Int.ofNat 2969171, Int.negSucc 5022551, Int.ofNat 2648825, Int.ofNat 1457439, Int.negSucc 3736644,
    Int.ofNat 2258210, Int.ofNat 737654, Int.negSucc 2256967, Int.ofNat 1358614, Int.ofNat 438519, Int.negSucc 1071341, Int.ofNat 665015, Int.ofNat 274644,
    Int.negSucc 475733, Int.ofNat 177010, Int.ofNat 110643, Int.negSucc 181814, Int.ofNat 14341, Int.ofNat 27452, Int.negSucc 48557, Int.ofNat 8332,
    Int.ofNat 12532, Int.negSucc 7537, Int.ofNat 3264, Int.ofNat 1989, Int.negSucc 877, Int.ofNat 1647, Int.ofNat 1118, Int.ofNat 486,
    Int.ofNat 552, Int.ofNat 186, Int.ofNat 57, Int.ofNat 57, Int.negSucc 8, Int.ofNat 10, Int.negSucc 2, Int.ofNat 1
],
  [
    Int.ofNat 581443082913, Int.negSucc 1370298996215, Int.ofNat 1880989937207, Int.negSucc 2417625306276, Int.ofNat 2677511439816, Int.negSucc 2480270416198, Int.ofNat 1846682214462, Int.negSucc 974523964710,
    Int.ofNat 134315078991, Int.ofNat 453642675143, Int.negSucc 699001623032, Int.ofNat 648313266059, Int.negSucc 431622123168, Int.ofNat 188054966975, Int.negSucc 10111001679, Int.negSucc 73775198913,
    Int.ofNat 83341040091, Int.negSucc 56683321023, Int.ofNat 25669596462, Int.negSucc 5700382218, Int.negSucc 1937828812, Int.ofNat 2404778282, Int.negSucc 856297435, Int.negSucc 165083774,
    Int.ofNat 327646180, Int.negSucc 132962850, Int.negSucc 21413198, Int.ofNat 51290179, Int.negSucc 24316895, Int.negSucc 581209, Int.ofNat 9852652, Int.negSucc 10171122,
    Int.ofNat 6030392, Int.negSucc 544720, Int.negSucc 3154589, Int.ofNat 3610904, Int.negSucc 2433129, Int.ofNat 2185348, Int.negSucc 2005113, Int.ofNat 203241,
    Int.ofNat 3232397, Int.negSucc 5128826, Int.ofNat 3045416, Int.ofNat 1640149, Int.negSucc 4873964, Int.ofNat 3660872, Int.ofNat 200777, Int.negSucc 3315473,
    Int.ofNat 2904294, Int.negSucc 123738, Int.negSucc 1935289, Int.ofNat 1702522, Int.negSucc 29113, Int.negSucc 910748, Int.ofNat 831608, Int.ofNat 49711,
    Int.negSucc 434081, Int.ofNat 255836, Int.ofNat 33514, Int.negSucc 176759, Int.ofNat 45021, Int.ofNat 10317, Int.negSucc 46428, Int.ofNat 17349,
    Int.ofNat 8234, Int.negSucc 8117, Int.ofNat 4965, Int.ofNat 1001, Int.negSucc 902, Int.ofNat 2151, Int.ofNat 737, Int.ofNat 492,
    Int.ofNat 538, Int.ofNat 72, Int.ofNat 88, Int.ofNat 24, Int.negSucc 2, Int.ofNat 7, Int.negSucc 2, Int.ofNat 1
],
  [
    Int.negSucc 1983340521309, Int.ofNat 3655255998242, Int.negSucc 2807703448587, Int.ofNat 1652864662429, Int.negSucc 481157000015, Int.negSucc 451411361784, Int.ofNat 996698212170, Int.negSucc 1140342593258,
    Int.ofNat 977688443477, Int.negSucc 657823479868, Int.ofNat 323228705697, Int.negSucc 68324069313, Int.negSucc 73014331901, Int.ofNat 115141218234, Int.negSucc 96287176808, Int.ofNat 55528370095,
    Int.negSucc 19183923345, Int.negSucc 2101443705, Int.ofNat 9142800726, Int.negSucc 7779410261, Int.ofNat 3818751241, Int.negSucc 687922386, Int.negSucc 649572995, Int.ofNat 679389174,
    Int.negSucc 248189320, Int.negSucc 75810971, Int.ofNat 142262237, Int.negSucc 59460392, Int.negSucc 23832866, Int.ofNat 41027323, Int.negSucc 12719819, Int.negSucc 14658363,
    Int.ofNat 17695678, Int.negSucc 5117221, Int.negSucc 4982884, Int.ofNat 5652352, Int.negSucc 1928701, Int.ofNat 903810, Int.negSucc 2325745, Int.ofNat 2159792,
    Int.ofNat 1417486, Int.negSucc 5062942, Int.ofNat 4654797, Int.negSucc 209782, Int.negSucc 4285115, Int.ofNat 4523057, Int.negSucc 1183800, Int.negSucc 2603024,
    Int.ofNat 3327194, Int.negSucc 992787, Int.negSucc 1441766, Int.ofNat 1891665, Int.negSucc 479988, Int.negSucc 663145, Int.ofNat 911989, Int.negSucc 168128,
    Int.negSucc 347128, Int.ofNat 301005, Int.negSucc 44598, Int.negSucc 153638, Int.ofNat 66508, Int.negSucc 8389, Int.negSucc 39561, Int.ofNat 24504,
    Int.ofNat 2415, Int.negSucc 7489, Int.ofNat 6863, Int.negSucc 864, Int.negSucc 288, Int.ofNat 2603, Int.ofNat 31, Int.ofNat 802,
    Int.ofNat 368, Int.negSucc 12, Int.ofNat 156, Int.negSucc 47, Int.ofNat 33, Int.negSucc 11, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.negSucc 469726379535, Int.ofNat 1033836610761, Int.negSucc 1274513160292, Int.ofNat 1552144184871, Int.negSucc 1736550357902, Int.ofNat 1729987737967, Int.negSucc 1504516159296, Int.ofNat 1108650102641,
    Int.negSucc 643095112902, Int.ofNat 218894198900, Int.ofNat 82590912910, Int.negSucc 231846652660, Int.ofNat 249685389930, Int.negSucc 187388074823, Int.ofNat 100651351611, Int.negSucc 29407678068,
    Int.negSucc 9945653280, Int.ofNat 20563468556, Int.negSucc 15045306180, Int.ofNat 5752965550, Int.ofNat 382073022, Int.negSucc 2111653767, Int.ofNat 1292900739, Int.negSucc 99669806,
    Int.negSucc 414073793, Int.ofNat 300207116, Int.negSucc 26132477, Int.negSucc 99023646, Int.ofNat 62308945, Int.ofNat 9587861, Int.negSucc 31771120, Int.ofNat 9489128,
    Int.ofNat 13307108, Int.negSucc 14195476, Int.ofNat 2557633, Int.ofNat 5251487, Int.negSucc 4556667, Int.ofNat 1940195, Int.negSucc 1783689, Int.ofNat 2359308,
    Int.negSucc 219424, Int.negSucc 3709452, Int.ofNat 5201016, Int.negSucc 2227906, Int.negSucc 2776948, Int.ofNat 4754626, Int.negSucc 2653854, Int.negSucc 1391431,
    Int.ofNat 3393593, Int.negSucc 1899307, Int.negSucc 711552, Int.ofNat 1922781, Int.negSucc 946873, Int.negSucc 323624, Int.ofNat 930519, Int.negSucc 392248,
    Int.negSucc 226673, Int.ofNat 329769, Int.negSucc 126244, Int.negSucc 120616, Int.ofNat 84757, Int.negSucc 28872, Int.negSucc 28810, Int.ofNat 28432,
    Int.negSucc 3739, Int.negSucc 4289, Int.ofNat 6057, Int.negSucc 1506, Int.ofNat 796, Int.ofNat 1841, Int.ofNat 299, Int.ofNat 663,
    Int.ofNat 223, Int.ofNat 65, Int.ofNat 61, Int.negSucc 6, Int.ofNat 10, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 769398266572, Int.negSucc 1548674958256, Int.ofNat 1541658962121, Int.negSucc 1432885838028, Int.ofNat 1148826086146, Int.negSucc 684109229501, Int.ofNat 120478999861, Int.ofNat 403729964610,
    Int.negSucc 755613243337, Int.ofNat 866073462225, Int.negSucc 754054769857, Int.ofNat 507770129190, Int.negSucc 238018104400, Int.ofNat 30823057809, Int.ofNat 78123123680, Int.negSucc 100606462996,
    Int.ofNat 73836049258, Int.negSucc 35370020333, Int.ofNat 7717488659, Int.ofNat 3810541100, Int.negSucc 4407793228, Int.ofNat 1420154821, Int.ofNat 666894712, Int.negSucc 939868991,
    Int.ofNat 342354408, Int.ofNat 137938127, Int.negSucc 207992909, Int.ofNat 68330320, Int.ofNat 36352062, Int.negSucc 40188341, Int.ofNat 3649669, Int.ofNat 12660455,
    Int.negSucc 3601584, Int.negSucc 7343689, Int.ofNat 7363512, Int.negSucc 1058648, Int.negSucc 2771074, Int.ofNat 3254125, Int.negSucc 3119741, Int.ofNat 3086598,
    Int.negSucc 1229956, Int.negSucc 2563365, Int.ofNat 5103370, Int.negSucc 3663266, Int.negSucc 1032493, Int.ofNat 4249082, Int.negSucc 3679619, Int.ofNat 57696,
    Int.ofNat 2909695, Int.negSucc 2548102, Int.ofNat 188894, Int.ofNat 1652569, Int.negSucc 1298284, Int.ofNat 110121, Int.ofNat 809015, Int.negSucc 577571,
    Int.negSucc 53631, Int.ofNat 307455, Int.negSucc 201879, Int.negSucc 66428, Int.ofNat 89119, Int.negSucc 48337, Int.negSucc 14348, Int.ofNat 29090,
    Int.negSucc 8710, Int.negSucc 1756, Int.ofNat 5537, Int.negSucc 1769, Int.ofNat 1193, Int.ofNat 1605, Int.ofNat 332, Int.ofNat 491,
    Int.ofNat 210, Int.ofNat 40, Int.ofNat 28, Int.ofNat 12, Int.negSucc 6, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.negSucc 532829090171, Int.ofNat 829432418173, Int.negSucc 204646278731, Int.negSucc 590701405696, Int.ofNat 1290537561683, Int.negSucc 1681333100319, Int.ofNat 1674740135103, Int.negSucc 1324561520394,
    Int.ofNat 786904579303, Int.negSucc 247145506572, Int.negSucc 151305728977, Int.ofNat 347566719664, Int.negSucc 362757561325, Int.ofNat 268071977462, Int.negSucc 142777428228, Int.ofNat 42593109215,
    Int.ofNat 11428445005, Int.negSucc 25747458729, Int.ofNat 18794939356, Int.negSucc 7301801418, Int.negSucc 68477521, Int.ofNat 2134532770, Int.negSucc 1316332116, Int.ofNat 112112648,
    Int.ofNat 392879654, Int.negSucc 294276290, Int.ofNat 47688923, Int.ofNat 75329132, Int.negSucc 66060334, Int.ofNat 17170465, Int.ofNat 10167622, Int.negSucc 12140671,
    Int.ofNat 6030816, Int.negSucc 1962868, Int.ofNat 1004430, Int.negSucc 883328, Int.ofNat 839512, Int.ofNat 390003, Int.negSucc 2767269, Int.ofNat 4533127,
    Int.negSucc 3280863, Int.negSucc 970085, Int.ofNat 4804576, Int.negSucc 4905232, Int.ofNat 790962, Int.ofNat 3298070, Int.negSucc 4233117, Int.ofNat 1475524,
    Int.ofNat 2016592, Int.negSucc 2828036, Int.ofNat 1081929, Int.ofNat 1129794, Int.negSucc 1456073, Int.ofNat 553855, Int.ofNat 557896, Int.negSucc 681546,
    Int.ofNat 140863, Int.ofNat 230907, Int.negSucc 255209, Int.ofNat 1826, Int.ofNat 77480, Int.negSucc 64697, Int.ofNat 3739, Int.ofNat 26822,
    Int.negSucc 14024, Int.ofNat 1314, Int.ofNat 5710, Int.negSucc 2981, Int.ofNat 1864, Int.ofNat 1773, Int.negSucc 282, Int.ofNat 747,
    Int.ofNat 82, Int.negSucc 43, Int.ofNat 111, Int.negSucc 57, Int.ofNat 29, Int.negSucc 11, Int.ofNat 3, Int.negSucc 1
]
]

private def st_HH_ccc6_p3 : List (List Int) := [
  [
    Int.negSucc 633201535415, Int.ofNat 1283564473577, Int.negSucc 1300876765166, Int.ofNat 1238983888228, Int.negSucc 1028048628494, Int.ofNat 659360116368, Int.negSucc 201741679193, Int.negSucc 226774702309,
    Int.ofNat 514297163336, Int.negSucc 605163737684, Int.ofNat 518453558767, Int.negSucc 329185138032, Int.ofNat 127448205434, Int.ofNat 20348230708, Int.negSucc 90048582079, Int.ofNat 94692032645,
    Int.negSucc 65213305228, Int.ofNat 30605613307, Int.negSucc 6982423348, Int.negSucc 2861300311, Int.ofNat 3675435277, Int.negSucc 1395791519, Int.negSucc 385165175, Int.ofNat 794339376,
    Int.negSucc 413534287, Int.negSucc 16739649, Int.ofNat 175281480, Int.negSucc 116683566, Int.ofNat 8536736, Int.ofNat 45392434, Int.negSucc 37744465, Int.ofNat 7162518,
    Int.ofNat 12774182, Int.negSucc 13296667, Int.ofNat 4707875, Int.ofNat 1474876, Int.negSucc 1351984, Int.negSucc 553251, Int.negSucc 293596, Int.ofNat 3461457,
    Int.negSucc 4755740, Int.ofNat 1679217, Int.ofNat 3227621, Int.negSucc 5593236, Int.ofNat 2887945, Int.ofNat 1704045, Int.negSucc 4258741, Int.ofNat 2807160,
    Int.ofNat 778336, Int.negSucc 2711868, Int.ofNat 1854499, Int.ofNat 432824, Int.negSucc 1389765, Int.ofNat 920534, Int.ofNat 220883, Int.negSucc 673838,
    Int.ofNat 308947, Int.ofNat 112530, Int.negSucc 266540, Int.ofNat 66298, Int.ofNat 49451, Int.negSucc 69735, Int.ofNat 22279, Int.ofNat 18313,
    Int.negSucc 16451, Int.ofNat 5944, Int.ofNat 3211, Int.negSucc 2898, Int.ofNat 2936, Int.ofNat 816, Int.negSucc 70, Int.ofNat 712,
    Int.negSucc 98, Int.ofNat 52, Int.ofNat 48, Int.negSucc 37, Int.ofNat 25, Int.negSucc 11, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.ofNat 610878375859, Int.negSucc 1053975292076, Int.ofNat 607712049493, Int.negSucc 30552463769, Int.negSucc 498995950444, Int.ofNat 839023872516, Int.negSucc 929918531812, Int.ofNat 801526055197,
    Int.negSucc 544733096670, Int.ofNat 265842419510, Int.negSucc 46131250853, Int.negSucc 78299752375, Int.ofNat 113882729926, Int.negSucc 92106702223, Int.ofNat 49028726252, Int.negSucc 10915356994,
    Int.negSucc 10669582747, Int.ofNat 16196028370, Int.negSucc 12147235444, Int.ofNat 5480036818, Int.negSucc 543046240, Int.negSucc 1435679424, Int.ofNat 1275799779, Int.negSucc 386627148,
    Int.negSucc 246027061, Int.ofNat 354324115, Int.negSucc 154866516, Int.negSucc 46013671, Int.ofNat 101268678, Int.negSucc 46112490, Int.negSucc 18861325, Int.ofNat 35719011,
    Int.negSucc 13964322, Int.negSucc 9001876, Int.ofNat 13464157, Int.negSucc 5224176, Int.negSucc 1237543, Int.ofNat 1348623, Int.ofNat 46454, Int.ofNat 1558662,
    Int.negSucc 4321961, Int.ofNat 3705900, Int.ofNat 652737, Int.negSucc 4960233, Int.ofNat 4572673, Int.negSucc 445486, Int.negSucc 3470303, Int.ofNat 3765296,
    Int.negSucc 706729, Int.negSucc 2127709, Int.ofNat 2386913, Int.negSucc 363240, Int.negSucc 1104088, Int.ofNat 1163835, Int.negSucc 150656, Int.negSucc 567111,
    Int.ofNat 427815, Int.negSucc 22455, Int.negSucc 240828, Int.ofNat 116361, Int.ofNat 14794, Int.negSucc 64555, Int.ofNat 36309, Int.ofNat 7395,
    Int.negSucc 15396, Int.ofNat 9353, Int.negSucc 96, Int.negSucc 1402, Int.ofNat 3173, Int.negSucc 180, Int.ofNat 555, Int.ofNat 304,
    Int.negSucc 83, Int.ofNat 124, Int.negSucc 55, Int.ofNat 31, Int.negSucc 13, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.ofNat 370204605602, Int.negSucc 780985212473, Int.ofNat 880087236039, Int.negSucc 979750755215, Int.ofNat 1012145330583, Int.negSucc 929568531311, Int.ofNat 725863644949, Int.negSucc 439893372081,
    Int.ofNat 139815883287, Int.ofNat 104294978682, Int.negSucc 246773602680, Int.ofNat 280084623342, Int.negSucc 231213612305, Int.ofNat 144697740651, Int.negSucc 62074597516, Int.ofNat 7622373605,
    Int.ofNat 14716874231, Int.negSucc 14880494577, Int.ofNat 6596589528, Int.ofNat 354809927, Int.negSucc 2667854376, Int.ofNat 1674566801, Int.ofNat 1094108, Int.negSucc 777633705,
    Int.ofNat 577854719, Int.negSucc 70202003, Int.negSucc 206042997, Int.ofNat 169404787, Int.negSucc 20821915, Int.negSucc 58856306, Int.ofNat 41610932, Int.ofNat 4549506,
    Int.negSucc 22465787, Int.ofNat 10473804, Int.ofNat 5405946, Int.negSucc 8899707, Int.ofNat 4188369, Int.negSucc 453288, Int.negSucc 132011, Int.ofNat 1079321,
    Int.negSucc 3580694, Int.ofNat 4458293, Int.negSucc 1632228, Int.negSucc 3240012, Int.ofNat 5119708, Int.negSucc 2533800, Int.negSucc 1834718, Int.ofNat 3947700,
    Int.negSucc 2181933, Int.negSucc 1010915, Int.ofNat 2505326, Int.negSucc 1193798, Int.negSucc 553442, Int.ofNat 1236400, Int.negSucc 553240, Int.negSucc 345618,
    Int.ofNat 493926, Int.negSucc 181083, Int.negSucc 175245, Int.ofNat 156243, Int.negSucc 30962, Int.negSucc 48834, Int.ofNat 46256, Int.negSucc 4853,
    Int.negSucc 11472, Int.ofNat 10053, Int.negSucc 1440, Int.negSucc 449, Int.ofNat 2638, Int.negSucc 12, Int.ofNat 288, Int.ofNat 285,
    Int.negSucc 50, Int.ofNat 33, Int.ofNat 8, Int.negSucc 7, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 64727895032, Int.negSucc 74159243246, Int.negSucc 48415236290, Int.ofNat 136262512922, Int.negSucc 94561214364, Int.negSucc 102419196054, Int.ofNat 391733508701, Int.negSucc 655031822086,
    Int.ofNat 782348269142, Int.negSucc 727453937375, Int.ofNat 524542965314, Int.negSucc 261908108093, Int.ofNat 33209344603, Int.ofNat 104133805486, Int.negSucc 143626861378, Int.ofNat 116685222500,
    Int.negSucc 66167707534, Int.ofNat 23850955027, Int.negSucc 1730376281, Int.negSucc 3685867647, Int.ofNat 1585383837, Int.ofNat 929179085, Int.negSucc 1400741576, Int.ofNat 547170911,
    Int.ofNat 257663971, Int.negSucc 427520863, Int.ofNat 183204697, Int.ofNat 56583715, Int.negSucc 109788383, Int.ofNat 44295524, Int.ofNat 15538600, Int.negSucc 22528489,
    Int.ofNat 3091542, Int.ofNat 8581330, Int.negSucc 5272087, Int.negSucc 1777109, Int.ofNat 4646492, Int.negSucc 3908730, Int.ofNat 2397624, Int.negSucc 170705,
    Int.negSucc 3041879, Int.ofNat 4962542, Int.negSucc 3486080, Int.negSucc 1178146, Int.ofNat 4672802, Int.negSucc 3987028, Int.ofNat 143165, Int.ofNat 3229078,
    Int.negSucc 3151641, Int.ofNat 382941, Int.ofNat 2038234, Int.negSucc 1765722, Int.ofNat 172966, Int.ofNat 1015791, Int.negSucc 851768, Int.negSucc 21283,
    Int.ofNat 437938, Int.negSucc 315965, Int.negSucc 61466, Int.ofNat 157787, Int.negSucc 75173, Int.negSucc 20098, Int.ofNat 47650, Int.negSucc 16831,
    Int.negSucc 5803, Int.ofNat 10614, Int.negSucc 3273, Int.ofNat 423, Int.ofNat 2664, Int.negSucc 437, Int.ofNat 278, Int.ofNat 324,
    Int.negSucc 157, Int.ofNat 65, Int.ofNat 10, Int.negSucc 25, Int.ofNat 19, Int.negSucc 10, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.ofNat 536531637781, Int.negSucc 852544048227, Int.ofNat 282179270233, Int.ofNat 406965756777, Int.negSucc 949498627693, Int.ofNat 1160702845184, Int.negSucc 1005514109023, Int.ofNat 593377261321,
    Int.negSucc 110486556523, Int.negSucc 269865807500, Int.ofNat 453763710548, Int.negSucc 444215341017, Int.ofNat 312896529581, Int.negSucc 150530578187, Int.ofNat 24432782979, Int.ofNat 39626668490,
    Int.negSucc 51003465668, Int.ofNat 34960413450, Int.negSucc 14533148121, Int.ofNat 1613006319, Int.ofNat 2489147863, Int.negSucc 1677963936, Int.negSucc 20024661, Int.ofNat 739773970,
    Int.negSucc 518075951, Int.ofNat 56944456, Int.ofNat 178843544, Int.negSucc 154993745, Int.ofNat 40393372, Int.ofNat 32439329, Int.negSucc 39400452, Int.ofNat 16755202,
    Int.ofNat 1884194, Int.negSucc 6533848, Int.ofNat 2918013, Int.ofNat 1159240, Int.negSucc 1441866, Int.negSucc 1571373, Int.ofNat 4518311, Int.negSucc 3830274,
    Int.negSucc 685630, Int.ofNat 5016144, Int.negSucc 5494418, Int.ofNat 1281928, Int.ofNat 3579473, Int.negSucc 4819276, Int.ofNat 2020020, Int.ofNat 1936182,
    Int.negSucc 3434958, Int.ofNat 1645601, Int.ofNat 1154564, Int.negSucc 1913343, Int.ofNat 840513, Int.ofNat 562809, Int.negSucc 938113, Int.ofNat 298174,
    Int.ofNat 265124, Int.negSucc 372009, Int.ofNat 66048, Int.ofNat 114478, Int.negSucc 101288, Int.ofNat 16688, Int.ofNat 37217, Int.negSucc 26838,
    Int.ofNat 3773, Int.ofNat 9008, Int.negSucc 6121, Int.ofNat 3118, Int.ofNat 1876, Int.negSucc 1280, Int.ofNat 1085, Int.negSucc 171,
    Int.negSucc 98, Int.ofNat 169, Int.negSucc 115, Int.ofNat 59, Int.negSucc 24, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 485327944882, Int.negSucc 904896535583, Int.ofNat 719586016487, Int.negSucc 449286721577, Int.ofNat 146189596294, Int.ofNat 130015342423, Int.negSucc 326825494247, Int.ofNat 413933072946,
    Int.negSucc 392143376731, Int.ofNat 291401082334, Int.negSucc 158105180688, Int.ofNat 37328183751, Int.ofNat 42022566677, Int.negSucc 73092174248, Int.ofNat 67062307101, Int.negSucc 43146054893,
    Int.ofNat 18498265775, Int.negSucc 2482881704, Int.negSucc 3616903798, Int.ofNat 3308121836, Int.negSucc 950626272, Int.negSucc 705601005, Int.ofNat 981347902, Int.negSucc 449824779,
    Int.negSucc 111177519, Int.ofNat 313693142, Int.negSucc 203418369, Int.ofNat 9996193, Int.ofNat 94583327, Int.negSucc 81672284, Int.ofNat 17421476, Int.ofNat 27753316,
    Int.negSucc 30302431, Int.ofNat 9476904, Int.ofNat 6755142, Int.negSucc 7562350, Int.ofNat 787138, Int.ofNat 2285074, Int.ofNat 1054839, Int.negSucc 4822227,
    Int.ofNat 3257428, Int.ofNat 2171875, Int.negSucc 6081054, Int.ofNat 4330542, Int.ofNat 1070501, Int.negSucc 4705682, Int.ofNat 3844404, Int.ofNat 48720,
    Int.negSucc 3056987, Int.ofNat 2698113, Int.ofNat 4973, Int.negSucc 1699506, Int.ofNat 1364751, Int.ofNat 9396, Int.negSucc 851755, Int.ofNat 545894,
    Int.ofNat 49461, Int.negSucc 357040, Int.ofNat 170117, Int.ofNat 50769, Int.negSucc 104032, Int.ofNat 47611, Int.ofNat 17720, Int.negSucc 27741,
    Int.ofNat 12132, Int.ofNat 3381, Int.negSucc 4992, Int.ofNat 4539, Int.ofNat 42, Int.negSucc 558, Int.ofNat 941, Int.negSucc 409,
    Int.ofNat 112, Int.ofNat 42, Int.negSucc 68, Int.ofNat 50, Int.negSucc 27, Int.ofNat 12, Int.negSucc 4, Int.ofNat 1
],
  [
    Int.negSucc 6824182903, Int.negSucc 23017502679, Int.ofNat 120383127156, Int.negSucc 245322711189, Int.ofNat 356512537795, Int.negSucc 419147383593, Int.ofNat 416246495400, Int.negSucc 352526047246,
    Int.ofNat 250161141884, Int.negSucc 139011011704, Int.ofNat 45694656016, Int.ofNat 14288488047, Int.negSucc 39014103170, Int.ofNat 37275164992, Int.negSucc 22576608906, Int.ofNat 6998379864,
    Int.ofNat 2608860544, Int.negSucc 5154450227, Int.ofNat 3277088696, Int.negSucc 455314127, Int.negSucc 1108972857, Int.ofNat 1067544569, Int.negSucc 250309871, Int.negSucc 398128988,
    Int.ofNat 485533172, Int.negSucc 192373739, Int.negSucc 104561804, Int.ofNat 187998044, Int.negSucc 91829122, Int.negSucc 29877439, Int.ofNat 71717462, Int.negSucc 37297814,
    Int.negSucc 10704554, Int.ofNat 27184275, Int.negSucc 14086203, Int.negSucc 2596276, Int.ofNat 6813456, Int.negSucc 2249776, Int.negSucc 395216, Int.negSucc 1933582,
    Int.ofNat 3807197, Int.negSucc 1292919, Int.negSucc 3713101, Int.ofNat 5587198, Int.negSucc 2149481, Int.negSucc 2768528, Int.ofNat 4610384, Int.negSucc 2189633,
    Int.negSucc 1648939, Int.ofNat 3145906, Int.negSucc 1330970, Int.negSucc 984346, Int.ofNat 1628556, Int.negSucc 633845, Int.negSucc 555461, Int.ofNat 700656,
    Int.negSucc 210034, Int.negSucc 266869, Int.ofNat 248495, Int.negSucc 30020, Int.negSucc 87077, Int.ofNat 70977, Int.negSucc 4499, Int.negSucc 23131,
    Int.ofNat 17142, Int.negSucc 1811, Int.negSucc 2368, Int.ofNat 4074, Int.negSucc 864, Int.ofNat 267, Int.ofNat 263, Int.negSucc 146,
    Int.ofNat 86, Int.negSucc 44, Int.ofNat 27, Int.negSucc 16, Int.ofNat 8, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 7512601503, Int.ofNat 47774141842, Int.negSucc 207751890259, Int.ofNat 392544681742, Int.negSucc 518370804670, Int.ofNat 526756640585, Int.negSucc 408433441518, Int.ofNat 204128554128,
    Int.ofNat 16501884294, Int.negSucc 186250134620, Int.ofNat 266632865067, Int.negSucc 257810903477, Int.ofNat 190251789184, Int.negSucc 105333943402, Int.ofNat 36131598806, Int.ofNat 2815968950,
    Int.negSucc 14454260732, Int.ofNat 10803957411, Int.negSucc 3694394219, Int.negSucc 498955500, Int.ofNat 1033771967, Int.ofNat 29622827, Int.negSucc 751499086, Int.ofNat 584657666,
    Int.negSucc 24643809, Int.negSucc 315855646, Int.ofNat 264772003, Int.negSucc 35958955, Int.negSucc 110601540, Int.ofNat 97991822, Int.negSucc 12061740, Int.negSucc 41891079,
    Int.ofNat 34638614, Int.negSucc 2037724, Int.negSucc 16268997, Int.ofNat 12686560, Int.negSucc 2113827, Int.negSucc 2920309, Int.ofNat 2689111, Int.negSucc 2624245,
    Int.ofNat 3381984, Int.negSucc 2387315, Int.negSucc 1422753, Int.ofNat 4842646, Int.negSucc 3976476, Int.negSucc 212398, Int.ofNat 3740214, Int.negSucc 3583127,
    Int.ofNat 340086, Int.ofNat 2525446, Int.negSucc 2272003, Int.ofNat 135644, Int.ofNat 1359050, Int.negSucc 1140712, Int.negSucc 37885, Int.ofNat 635230,
    Int.negSucc 447811, Int.negSucc 74894, Int.ofNat 257963, Int.negSucc 120319, Int.negSucc 36552, Int.ofNat 78432, Int.negSucc 29775, Int.negSucc 11617,
    Int.ofNat 18971, Int.negSucc 5837, Int.negSucc 827, Int.ofNat 4090, Int.negSucc 1275, Int.ofNat 40, Int.ofNat 536, Int.negSucc 316,
    Int.ofNat 80, Int.ofNat 32, Int.negSucc 46, Int.ofNat 28, Int.negSucc 12, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0
]
]

private def st_HH_ccc6_p4 : List (List Int) := [
  [
    Int.negSucc 120637939978, Int.ofNat 212080816170, Int.negSucc 150910378722, Int.ofNat 118299855007, Int.negSucc 165600729731, Int.ofNat 296581110450, Int.negSucc 459697953550, Int.ofNat 575807648163,
    Int.negSucc 582847721844, Int.ofNat 469285759089, Int.negSucc 277311483510, Int.ofNat 77021454238, Int.ofNat 70126405372, Int.negSucc 136932333681, Int.ofNat 133698930563, Int.negSucc 92659728991,
    Int.ofNat 46715530648, Int.negSucc 15148529284, Int.ofNat 1288582588, Int.ofNat 1126853883, Int.ofNat 206872096, Int.negSucc 942677416, Int.ofNat 433236678, Int.ofNat 309120118,
    Int.negSucc 512762039, Int.ofNat 226860816, Int.ofNat 105090825, Int.negSucc 199500615, Int.ofNat 95058807, Int.ofNat 28719347, Int.negSucc 64124612, Int.ofNat 28389269,
    Int.ofNat 11968733, Int.negSucc 21171763, Int.ofNat 8004072, Int.ofNat 5236094, Int.negSucc 8553820, Int.ofNat 5303489, Int.negSucc 1010207, Int.negSucc 2742307,
    Int.ofNat 4974307, Int.negSucc 4467450, Int.ofNat 811229, Int.ofNat 3760007, Int.negSucc 4995204, Int.ofNat 2081202, Int.ofNat 2107417, Int.negSucc 3923813,
    Int.ofNat 2078454, Int.ofNat 1222374, Int.negSucc 2478708, Int.ofNat 1164701, Int.ofNat 677714, Int.negSucc 1279771, Int.ofNat 469987, Int.ofNat 362341,
    Int.negSucc 539844, Int.ofNat 137602, Int.ofNat 179202, Int.negSucc 169308, Int.ofNat 28413, Int.ofNat 59636, Int.negSucc 46245, Int.ofNat 5120,
    Int.ofNat 15744, Int.negSucc 9857, Int.ofNat 2639, Int.ofNat 3193, Int.negSucc 2225, Int.ofNat 779, Int.ofNat 287, Int.negSucc 421,
    Int.ofNat 227, Int.negSucc 45, Int.negSucc 31, Int.ofNat 39, Int.negSucc 25, Int.ofNat 12, Int.negSucc 4, Int.ofNat 1
],
  [
    Int.negSucc 647813453758, Int.ofNat 1086078517932, Int.negSucc 547795127039, Int.negSucc 92620799887, Int.ofNat 581511740672, Int.negSucc 753658566094, Int.ofNat 595551250154, Int.negSucc 230158956898,
    Int.negSucc 159366660818, Int.ofNat 420401582488, Int.negSucc 489337624479, Int.ofNat 396201251419, Int.negSucc 225627439076, Int.ofNat 64127399628, Int.ofNat 37165425436, Int.negSucc 71137692691,
    Int.ofNat 60109603877, Int.negSucc 33469595846, Int.ofNat 11490004498, Int.negSucc 802641600, Int.negSucc 1317688450, Int.ofNat 189436619, Int.ofNat 698721561, Int.negSucc 548297304,
    Int.negSucc 5318857, Int.ofNat 306414671, Int.negSucc 236797920, Int.ofNat 31126113, Int.ofNat 90179983, Int.negSucc 83537691, Int.ofNat 22672668, Int.ofNat 19053435,
    Int.negSucc 22844953, Int.ofNat 7503763, Int.ofNat 5380643, Int.negSucc 7627238, Int.ofNat 2215587, Int.ofNat 4199595, Int.negSucc 6638245, Int.ofNat 3206314,
    Int.ofNat 2834347, Int.negSucc 6349015, Int.ofNat 4588812, Int.ofNat 1013621, Int.negSucc 5014676, Int.ofNat 4285163, Int.negSucc 229078, Int.negSucc 3265882,
    Int.ofNat 3311972, Int.negSucc 443698, Int.negSucc 1975604, Int.ofNat 1863271, Int.negSucc 209065, Int.negSucc 1043569, Int.ofNat 827700, Int.negSucc 23726,
    Int.negSucc 466230, Int.ofNat 302532, Int.ofNat 44290, Int.negSucc 162829, Int.ofNat 85021, Int.ofNat 21089, Int.negSucc 47712, Int.ofNat 22312,
    Int.ofNat 5860, Int.negSucc 10407, Int.ofNat 6988, Int.negSucc 10, Int.negSucc 1943, Int.ofNat 1735, Int.negSucc 683, Int.ofNat 15,
    Int.ofNat 199, Int.negSucc 176, Int.ofNat 99, Int.negSucc 42, Int.ofNat 14, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 347641320299, Int.ofNat 623504317753, Int.negSucc 429260260724, Int.ofNat 168530254557, Int.ofNat 86958218542, Int.negSucc 273550084090, Int.ofNat 355283599281, Int.negSucc 332265950542,
    Int.ofNat 235457120718, Int.negSucc 111150028210, Int.ofNat 2405256463, Int.ofNat 64789184599, Int.negSucc 85942517564, Int.ofNat 73222334203, Int.negSucc 45556535433, Int.ofNat 19176883695,
    Int.negSucc 2508803878, Int.negSucc 3803059758, Int.ofNat 3578923539, Int.negSucc 1275752671, Int.negSucc 356261541, Int.ofNat 659100786, Int.negSucc 208042782, Int.negSucc 241769766,
    Int.ofNat 339857696, Int.negSucc 161525601, Int.negSucc 53843903, Int.ofNat 144651870, Int.negSucc 102430072, Int.ofNat 11509707, Int.ofNat 46622392, Int.negSucc 47057130,
    Int.ofNat 15033201, Int.ofNat 11982025, Int.negSucc 15952054, Int.ofNat 4312551, Int.ofNat 5560907, Int.negSucc 4811746, Int.negSucc 2600601, Int.ofNat 6567778,
    Int.negSucc 2990159, Int.negSucc 3654720, Int.ofNat 6697983, Int.negSucc 3194930, Int.negSucc 2605203, Int.ofNat 5178140, Int.negSucc 2911847, Int.negSucc 1330521,
    Int.ofNat 3530168, Int.negSucc 2111652, Int.negSucc 767295, Int.ofNat 1990736, Int.negSucc 1079246, Int.negSucc 471298, Int.ofNat 925228, Int.negSucc 409751,
    Int.negSucc 248301, Int.ofNat 371172, Int.negSucc 104281, Int.negSucc 103036, Int.ofNat 114393, Int.negSucc 24927, Int.negSucc 31149, Int.ofNat 30826,
    Int.negSucc 6235, Int.negSucc 5297, Int.ofNat 7715, Int.negSucc 2910, Int.negSucc 174, Int.ofNat 1284, Int.negSucc 991, Int.ofNat 428,
    Int.negSucc 55, Int.negSucc 84, Int.ofNat 93, Int.negSucc 62, Int.ofNat 31, Int.negSucc 13, Int.ofNat 5, Int.negSucc 1
],
  [
    Int.negSucc 188531238934, Int.ofNat 352045397022, Int.negSucc 287926249757, Int.ofNat 211542011019, Int.negSucc 151326811852, Int.ofNat 123063598958, Int.negSucc 123672210126, Int.ofNat 135757790550,
    Int.negSucc 139180358337, Int.ofNat 122285237082, Int.negSucc 86638043719, Int.ofNat 43772762900, Int.negSucc 7293071529, Int.negSucc 14350247739, Int.ofNat 20614065204, Int.negSucc 16811486620,
    Int.ofNat 9733404801, Int.negSucc 4048295072, Int.ofNat 1172762895, Int.negSucc 303265322, Int.ofNat 137627021, Int.ofNat 31876881, Int.negSucc 226612397, Int.ofNat 249203738,
    Int.negSucc 73002560, Int.negSucc 128976394, Int.ofNat 187254583, Int.negSucc 90079520, Int.negSucc 43773390, Int.ofNat 99895291, Int.negSucc 61496843, Int.negSucc 7556607,
    Int.ofNat 42071152, Int.negSucc 29290957, Int.ofNat 186766, Int.ofNat 13602317, Int.negSucc 7860462, Int.negSucc 2196066, Int.ofNat 3392919, Int.ofNat 2208740,
    Int.negSucc 5156810, Int.ofNat 1529807, Int.ofNat 4494494, Int.negSucc 5799949, Int.ofNat 1475193, Int.ofNat 3623115, Int.negSucc 4610822, Int.ofNat 1401772,
    Int.ofNat 2351469, Int.negSucc 3135410, Int.ofNat 838119, Int.ofNat 1419631, Int.negSucc 1657174, Int.ofNat 283266, Int.ofNat 735170, Int.negSucc 687331,
    Int.ofNat 43852, Int.ofNat 333497, Int.negSucc 220928, Int.negSucc 16144, Int.ofNat 111464, Int.negSucc 60797, Int.negSucc 6760, Int.ofNat 28971,
    Int.negSucc 14140, Int.ofNat 1512, Int.ofNat 4502, Int.negSucc 3025, Int.ofNat 1114, Int.negSucc 86, Int.negSucc 137, Int.ofNat 118,
    Int.negSucc 84, Int.ofNat 63, Int.negSucc 43, Int.ofNat 25, Int.negSucc 12, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 147339685888, Int.ofNat 229728279603, Int.negSucc 60795322425, Int.negSucc 145463364977, Int.ofNat 309900673875, Int.negSucc 373463787682, Int.ofNat 319613277938, Int.negSucc 177238493451,
    Int.ofNat 4175928580, Int.ofNat 139548890207, Int.negSucc 215628636394, Int.ofNat 218186520426, Int.negSucc 168642112208, Int.ofNat 100129785478, Int.negSucc 40948058755, Int.ofNat 4956093801,
    Int.ofNat 8545530539, Int.negSucc 8387276210, Int.ofNat 3962241584, Int.negSucc 721841924, Int.negSucc 218088125, Int.negSucc 4435815, Int.ofNat 194867793, Int.negSucc 33318483,
    Int.negSucc 190288505, Int.ofNat 199536159, Int.negSucc 25127189, Int.negSucc 126947997, Int.ofNat 129380654, Int.negSucc 26529770, Int.negSucc 60691497, Int.ofNat 66800314,
    Int.negSucc 18191330, Int.negSucc 23397283, Int.ofNat 27496269, Int.negSucc 8655941, Int.negSucc 6180357, Int.ofNat 6506689, Int.negSucc 1135661, Int.negSucc 89663,
    Int.negSucc 2456632, Int.ofNat 3112663, Int.ofNat 712378, Int.negSucc 4679895, Int.ofNat 4196398, Int.ofNat 272773, Int.negSucc 3914420, Int.ofNat 3539965,
    Int.negSucc 95244, Int.negSucc 2756279, Int.ofNat 2275558, Int.ofNat 70977, Int.negSucc 1598078, Int.ofNat 1074356, Int.ofNat 165441, Int.negSucc 746681,
    Int.ofNat 401243, Int.ofNat 146021, Int.negSucc 285538, Int.ofNat 108632, Int.ofNat 65497, Int.negSucc 85937, Int.ofNat 25697, Int.ofNat 19648,
    Int.negSucc 18867, Int.ofNat 5740, Int.ofNat 3672, Int.negSucc 3704, Int.ofNat 1051, Int.ofNat 591, Int.negSucc 739, Int.ofNat 326,
    Int.negSucc 6, Int.negSucc 96, Int.ofNat 82, Int.negSucc 44, Int.ofNat 17, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 209524403389, Int.negSucc 372926268554, Int.ofNat 264477373576, Int.negSucc 164143588715, Int.ofNat 137690959788, Int.negSucc 204626647511, Int.ofNat 326472990779, Int.negSucc 430815863166,
    Int.ofNat 454103044225, Int.negSucc 375968073446, Int.ofNat 225874044996, Int.negSucc 61927830294, Int.negSucc 61834620099, Int.ofNat 119553881188, Int.negSucc 117910708757, Int.ofNat 83352209262,
    Int.negSucc 43731313022, Int.ofNat 15720921369, Int.negSucc 2554065321, Int.negSucc 695063167, Int.ofNat 274199296, Int.ofNat 206671352, Int.negSucc 40542569, Int.negSucc 212051088,
    Int.ofNat 158673681, Int.ofNat 69853932, Int.negSucc 184994382, Int.ofNat 102950031, Int.ofNat 42669118, Int.negSucc 102949600, Int.ofNat 56659821, Int.ofNat 17567668,
    Int.negSucc 47533524, Int.ofNat 27422586, Int.ofNat 4408943, Int.negSucc 17820411, Int.ofNat 11790192, Int.negSucc 1759498, Int.negSucc 2814767, Int.ofNat 3361430,
    Int.negSucc 3409262, Int.ofNat 3282770, Int.negSucc 925818, Int.negSucc 2830943, Int.ofNat 4557302, Int.negSucc 2239725, Int.negSucc 1687233, Int.ofNat 3681847,
    Int.negSucc 2209344, Int.negSucc 1026259, Int.ofNat 2449398, Int.negSucc 1287057, Int.negSucc 687260, Int.ofNat 1272731, Int.negSucc 515001, Int.negSucc 383456,
    Int.ofNat 545706, Int.negSucc 138820, Int.negSucc 184351, Int.ofNat 183100, Int.negSucc 25222, Int.negSucc 66123, Int.ofNat 52770, Int.negSucc 2991,
    Int.negSucc 17323, Int.ofNat 13434, Int.negSucc 1764, Int.negSucc 3603, Int.ofNat 3142, Int.negSucc 985, Int.negSucc 318, Int.ofNat 544,
    Int.negSucc 315, Int.ofNat 87, Int.ofNat 16, Int.negSucc 35, Int.ofNat 24, Int.negSucc 12, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.ofNat 677242137638, Int.negSucc 1158275076053, Int.ofNat 654507583801, Int.negSucc 55465046136, Int.negSucc 402664548239, Int.ofNat 568437479400, Int.negSucc 433202270835, Int.ofNat 114370927175,
    Int.ofNat 218160674712, Int.negSucc 427151017722, Int.ofNat 460631515501, Int.negSucc 352887677314, Int.ofNat 185309452203, Int.negSucc 36573237050, Int.negSucc 50486734417, Int.ofNat 74262083075,
    Int.negSucc 58646809912, Int.ofNat 31595632238, Int.negSucc 10869723216, Int.ofNat 1184858029, Int.ofNat 829735532, Int.negSucc 158451870, Int.negSucc 313827736, Int.ofNat 116037509,
    Int.ofNat 187384554, Int.negSucc 205117958, Int.ofNat 17935537, Int.ofNat 123368121, Int.negSucc 109154515, Int.ofNat 11850575, Int.ofNat 54762243, Int.negSucc 50008846,
    Int.ofNat 8692796, Int.ofNat 20922853, Int.negSucc 22372533, Int.ofNat 7574804, Int.ofNat 5754051, Int.negSucc 10265108, Int.ofNat 7608309, Int.negSucc 1549498,
    Int.negSucc 4027945, Int.ofNat 6366165, Int.negSucc 4198325, Int.negSucc 771219, Int.ofNat 4575385, Int.negSucc 4088537, Int.ofNat 516527, Int.ofNat 2767138,
    Int.negSucc 3171518, Int.ofNat 696662, Int.ofNat 1680791, Int.negSucc 1881993, Int.ofNat 290108, Int.ofNat 923010, Int.negSucc 832495, Int.ofNat 50574,
    Int.ofNat 428133, Int.negSucc 294473, Int.negSucc 26193, Int.ofNat 159978, Int.negSucc 87827, Int.negSucc 15537, Int.ofNat 50498, Int.negSucc 24922,
    Int.negSucc 1783, Int.ofNat 11887, Int.negSucc 7744, Int.ofNat 1451, Int.ofNat 1659, Int.negSucc 1792, Int.ofNat 877, Int.negSucc 144,
    Int.negSucc 144, Int.ofNat 161, Int.negSucc 98, Int.ofNat 43, Int.negSucc 15, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 368003527246, Int.negSucc 646531010352, Int.ofNat 408045292888, Int.negSucc 98647524095, Int.negSucc 185516949715, Int.ofNat 365835781797, Int.negSucc 407456617419, Int.ofNat 326129957288,
    Int.negSucc 174731398471, Int.ofNat 17469284823, Int.ofNat 95725972113, Int.negSucc 143934853007, Int.ofNat 135028485352, Int.negSucc 93954956458, Int.ofNat 47515243003, Int.negSucc 13296253733,
    Int.negSucc 3595849542, Int.ofNat 7172877724, Int.negSucc 4578481719, Int.ofNat 1367409108, Int.ofNat 186006254, Int.negSucc 282584297, Int.negSucc 66930175, Int.ofNat 204561804,
    Int.negSucc 74449540, Int.negSucc 92996009, Int.ofNat 132765345, Int.negSucc 56771419, Int.negSucc 32933007, Int.ofNat 64485504, Int.negSucc 38171882, Int.negSucc 4157792,
    Int.ofNat 26389311, Int.negSucc 21097767, Int.ofNat 1979642, Int.ofNat 12507375, Int.negSucc 13233575, Int.ofNat 3323028, Int.ofNat 7428826, Int.negSucc 10232372,
    Int.ofNat 4310148, Int.ofNat 4066214, Int.negSucc 7695501, Int.ofNat 4389439, Int.ofNat 1935522, Int.negSucc 5227270, Int.ofNat 3472934, Int.ofNat 674265,
    Int.negSucc 3310734, Int.ofNat 2427381, Int.ofNat 308646, Int.negSucc 1959855, Int.ofNat 1242276, Int.ofNat 293123, Int.negSucc 933187, Int.ofNat 474806,
    Int.ofNat 200301, Int.negSucc 368337, Int.ofNat 132841, Int.ofNat 92776, Int.negSucc 117294, Int.ofNat 34382, Int.ofNat 29220, Int.negSucc 30433,
    Int.ofNat 9946, Int.ofNat 4863, Int.negSucc 6839, Int.ofNat 3185, Int.ofNat 28, Int.negSucc 1133, Int.ofNat 909, Int.negSucc 379,
    Int.ofNat 26, Int.ofNat 99, Int.negSucc 99, Int.ofNat 63, Int.negSucc 31, Int.ofNat 13, Int.negSucc 4, Int.ofNat 1
]
]

private def st_HH_ccc6_p5 : List (List Int) := [
  [
    Int.ofNat 24712813002, Int.negSucc 55058512197, Int.ofNat 67386980174, Int.negSucc 75728660917, Int.ofNat 70346481391, Int.negSucc 48861809849, Int.ofNat 17936137302, Int.ofNat 10601403516,
    Int.negSucc 26414067312, Int.ofNat 25871217906, Int.negSucc 12964599611, Int.negSucc 3933817955, Int.ofNat 16918980422, Int.negSucc 22032750611, Int.ofNat 19865441631, Int.negSucc 13768817997,
    Int.ofNat 7352706440, Int.negSucc 2796354925, Int.ofNat 526955041, Int.ofNat 130384175, Int.negSucc 89585114, Int.negSucc 36524278, Int.ofNat 40422811, Int.ofNat 34387816,
    Int.negSucc 86508266, Int.ofNat 68479374, Int.negSucc 3137806, Int.negSucc 54113458, Int.ofNat 64127686, Int.negSucc 29026195, Int.negSucc 16726173, Int.ofNat 37483689,
    Int.negSucc 24475195, Int.negSucc 3217572, Int.ofNat 19134007, Int.negSucc 13282073, Int.negSucc 3004494, Int.ofNat 12194248, Int.negSucc 7124979, Int.negSucc 4238825,
    Int.ofNat 9641399, Int.negSucc 5003784, Int.negSucc 3552160, Int.ofNat 7420775, Int.negSucc 3849827, Int.negSucc 2353022, Int.ofNat 5009492, Int.negSucc 2753143,
    Int.negSucc 1311850, Int.ofNat 3196010, Int.negSucc 1702523, Int.negSucc 903203, Int.ofNat 1752672, Int.negSucc 694897, Int.negSucc 542835, Int.ofNat 760654,
    Int.negSucc 191742, Int.negSucc 269836, Int.ofNat 260199, Int.negSucc 28038, Int.negSucc 101409, Int.ofNat 75997, Int.negSucc 1719, Int.negSucc 28372,
    Int.ofNat 19986, Int.negSucc 3002, Int.negSucc 4883, Int.ofNat 4570, Int.negSucc 1922, Int.ofNat 151, Int.ofNat 407, Int.negSucc 371,
    Int.ofNat 210, Int.negSucc 92, Int.ofNat 32, Int.negSucc 8, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 50498935217, Int.negSucc 75599994879, Int.ofNat 7339781918, Int.ofNat 82147291161, Int.negSucc 163791005039, Int.ofNat 210349099245, Int.negSucc 206007337090, Int.ofNat 152469333098,
    Int.negSucc 68313773897, Int.negSucc 18727059935, Int.ofNat 83198642096, Int.negSucc 111544213022, Int.ofNat 105407295782, Int.negSucc 77747340257, Int.ofNat 44801357807, Int.negSucc 18644341269,
    Int.ofNat 3829063447, Int.ofNat 1421960457, Int.negSucc 1575417742, Int.ofNat 456763976, Int.ofNat 161590275, Int.negSucc 163712715, Int.ofNat 4279096, Int.ofNat 45053310,
    Int.negSucc 13112431, Int.ofNat 6609027, Int.negSucc 38952292, Int.ofNat 51161711, Int.negSucc 13223573, Int.negSucc 38984877, Int.ofNat 53208219, Int.negSucc 21349415,
    Int.negSucc 19521748, Int.ofNat 31695358, Int.negSucc 12991530, Int.negSucc 9842071, Int.ofNat 14611569, Int.negSucc 2875082, Int.negSucc 8061898, Int.ofNat 6783644,
    Int.ofNat 2229660, Int.negSucc 7521623, Int.ofNat 4079751, Int.ofNat 3143746, Int.negSucc 6162524, Int.ofNat 2690976, Int.ofNat 2446101, Int.negSucc 4219382,
    Int.ofNat 1844755, Int.ofNat 1658844, Int.negSucc 2678325, Int.ofNat 867502, Int.ofNat 1113371, Int.negSucc 1310781, Int.ofNat 239203, Int.ofNat 591642,
    Int.negSucc 502339, Int.ofNat 3277, Int.ofNat 250677, Int.negSucc 151809, Int.negSucc 24016, Int.ofNat 85438, Int.negSucc 41288, Int.negSucc 7224,
    Int.ofNat 20552, Int.negSucc 11062, Int.ofNat 831, Int.ofNat 2588, Int.negSucc 1864, Int.ofNat 597, Int.negSucc 27, Int.negSucc 49,
    Int.ofNat 6, Int.ofNat 12, Int.negSucc 7, Int.ofNat 0, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 461602371287, Int.ofNat 810593476047, Int.negSucc 527892724726, Int.ofNat 209809399156, Int.ofNat 2897786711, Int.negSucc 36119235112, Int.negSucc 86684161024, Int.ofNat 268823965125,
    Int.negSucc 400179554067, Int.ofNat 414743214366, Int.negSucc 315002966498, Int.ofNat 156199107501, Int.negSucc 7322627935, Int.negSucc 84972672410, Int.ofNat 111271934949, Int.negSucc 91374557618,
    Int.ofNat 54727947167, Int.negSucc 23470119886, Int.ofNat 5957455775, Int.ofNat 60766743, Int.negSucc 521358954, Int.negSucc 107159779, Int.ofNat 235268551, Int.negSucc 31375432,
    Int.negSucc 71476060, Int.ofNat 14328995, Int.ofNat 37458449, Int.negSucc 1902419, Int.negSucc 55637314, Int.ofNat 53314047, Int.ofNat 2793493, Int.negSucc 47278024,
    Int.ofNat 40214032, Int.negSucc 1787615, Int.negSucc 23812482, Int.ofNat 18874616, Int.ofNat 74584, Int.negSucc 9484529, Int.ofNat 4217910, Int.ofNat 3714789,
    Int.negSucc 3903180, Int.negSucc 1829348, Int.ofNat 5191902, Int.negSucc 2204812, Int.negSucc 3157308, Int.ofNat 4566843, Int.negSucc 1351092, Int.negSucc 2505272,
    Int.ofNat 3341385, Int.negSucc 831063, Int.negSucc 1840527, Int.ofNat 1975820, Int.negSucc 197634, Int.negSucc 1099399, Int.ofNat 869911, Int.ofNat 63221,
    Int.negSucc 515744, Int.ofNat 288694, Int.ofNat 83864, Int.negSucc 188930, Int.ofNat 76465, Int.ofNat 39861, Int.negSucc 54138, Int.ofNat 16487,
    Int.ofNat 10454, Int.negSucc 11616, Int.ofNat 2883, Int.ofNat 2258, Int.negSucc 2189, Int.ofNat 463, Int.ofNat 518, Int.negSucc 550,
    Int.ofNat 243, Int.negSucc 12, Int.negSucc 67, Int.ofNat 61, Int.negSucc 35, Int.ofNat 16, Int.negSucc 6, Int.ofNat 1
],
  [
    Int.negSucc 733362623576, Int.ofNat 1265703858365, Int.negSucc 745139904861, Int.ofNat 113158136916, Int.ofNat 393684867327, Int.negSucc 614725295911, Int.ofNat 525038702540, Int.negSucc 226230700359,
    Int.negSucc 118613449111, Int.ofNat 366110458269, Int.negSucc 448323121581, Int.ofNat 381823269518, Int.negSucc 236580296164, Int.ofNat 89770389419, Int.ofNat 9249923136, Int.negSucc 49509449737,
    Int.ofNat 47626272926, Int.negSucc 28603144389, Int.ofNat 10916923984, Int.negSucc 1562010566, Int.negSucc 847218582, Int.ofNat 359994573, Int.ofNat 224112268, Int.negSucc 204443008,
    Int.negSucc 23398019, Int.ofNat 84316595, Int.ofNat 7339919, Int.negSucc 69582108, Int.ofNat 27966129, Int.ofNat 45667040, Int.negSucc 63696754, Int.ofNat 20322958,
    Int.ofNat 28248405, Int.negSucc 37737393, Int.ofNat 14256438, Int.ofNat 9690199, Int.negSucc 14376657, Int.ofNat 5536156, Int.ofNat 1655296, Int.negSucc 1562398,
    Int.negSucc 695140, Int.negSucc 66029, Int.ofNat 2806390, Int.negSucc 3262573, Int.negSucc 29916, Int.ofNat 3296465, Int.negSucc 3162126, Int.ofNat 232264,
    Int.ofNat 2505469, Int.negSucc 2416817, Int.ofNat 72131, Int.ofNat 1707326, Int.negSucc 1304748, Int.negSucc 155394, Int.ofNat 900165, Int.negSucc 509099,
    Int.negSucc 160291, Int.ofNat 366262, Int.negSucc 143665, Int.negSucc 88236, Int.ofNat 120900, Int.negSucc 27644, Int.negSucc 38372, Int.ofNat 35873,
    Int.negSucc 5193, Int.negSucc 12927, Int.ofNat 11689, Int.negSucc 3269, Int.negSucc 2277, Int.ofNat 3152, Int.negSucc 1790, Int.ofNat 428,
    Int.ofNat 210, Int.negSucc 310, Int.ofNat 212, Int.negSucc 105, Int.ofNat 42, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.negSucc 90179786265, Int.ofNat 157294086314, Int.negSucc 87768294718, Int.negSucc 24711909816, Int.ofNat 163849852291, Int.negSucc 296906895015, Int.ofNat 383018032303, Int.negSucc 390961947702,
    Int.ofNat 315824836043, Int.negSucc 183449569887, Int.ofNat 39065962395, Int.ofNat 73447518166, Int.negSucc 129756584977, Int.ofNat 131335686676, Int.negSucc 98478007109, Int.ofNat 56381361689,
    Int.negSucc 23098664649, Int.ofNat 4892130770, Int.ofNat 1131340551, Int.negSucc 1172657409, Int.ofNat 52923684, Int.ofNat 335559549, Int.negSucc 119801285, Int.negSucc 94939108,
    Int.ofNat 80559138, Int.ofNat 20966345, Int.negSucc 44456126, Int.negSucc 12498854, Int.ofNat 56029462, Int.negSucc 34831663, Int.negSucc 18269672, Int.ofNat 46014806,
    Int.negSucc 29960874, Int.negSucc 3538242, Int.ofNat 22408725, Int.negSucc 18430238, Int.ofNat 4421142, Int.ofNat 5263457, Int.negSucc 7090294, Int.ofNat 5047962,
    Int.negSucc 2327973, Int.negSucc 504889, Int.ofNat 3055147, Int.negSucc 4046065, Int.ofNat 1977798, Int.ofNat 1535544, Int.negSucc 3276395, Int.ofNat 2151080,
    Int.ofNat 570153, Int.negSucc 2294578, Int.ofNat 1557409, Int.ofNat 435220, Int.negSucc 1381712, Int.ofNat 714874, Int.ofNat 342828, Int.negSucc 631914,
    Int.ofNat 219821, Int.ofNat 192620, Int.negSucc 228637, Int.ofNat 46819, Int.ofNat 86060, Int.negSucc 77424, Int.ofNat 10650, Int.ofNat 29266,
    Int.negSucc 26701, Int.ofNat 7653, Int.ofNat 5183, Int.negSucc 7213, Int.ofNat 3907, Int.negSucc 652, Int.negSucc 740, Int.ofNat 788,
    Int.negSucc 418, Int.ofNat 125, Int.ofNat 2, Int.negSucc 29, Int.ofNat 21, Int.negSucc 10, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.ofNat 417734741868, Int.negSucc 721890311177, Int.ofNat 432109751001, Int.negSucc 92524355880, Int.negSucc 159243092536, Int.ofNat 240138534165, Int.negSucc 154043555849, Int.negSucc 22867990099,
    Int.ofNat 190096909156, Int.negSucc 274147131396, Int.ofNat 256259106541, Int.negSucc 167267888265, Int.ofNat 59843419174, Int.ofNat 21982439077, Int.negSucc 59800177983, Int.ofNat 59880112911,
    Int.negSucc 40765602794, Int.ofNat 19840557486, Int.negSucc 6126989099, Int.ofNat 428932134, Int.ofNat 529431166, Int.negSucc 76741697, Int.negSucc 179492761, Int.ofNat 84686925,
    Int.ofNat 40631496, Int.negSucc 39057176, Int.negSucc 20018474, Int.ofNat 35089057, Int.ofNat 2919038, Int.negSucc 38957251, Int.ofNat 35548660, Int.negSucc 3546450,
    Int.negSucc 23640256, Int.ofNat 27082164, Int.negSucc 12176005, Int.negSucc 5332015, Int.ofNat 14095976, Int.negSucc 12222158, Int.ofNat 4145673, Int.ofNat 4376974,
    Int.negSucc 8367968, Int.ofNat 6056616, Int.negSucc 239909, Int.negSucc 4669547, Int.ofNat 5064931, Int.negSucc 1366613, Int.negSucc 2396608, Int.ofNat 3298505,
    Int.negSucc 1367575, Int.negSucc 1213817, Int.ofNat 2058508, Int.negSucc 779390, Int.negSucc 790802, Int.ofNat 1048193, Int.negSucc 229085, Int.negSucc 443009,
    Int.ofNat 404090, Int.negSucc 23218, Int.negSucc 183768, Int.ofNat 129878, Int.ofNat 1701, Int.negSucc 57080, Int.ofNat 37357, Int.negSucc 3571,
    Int.negSucc 10964, Int.ofNat 8999, Int.negSucc 2995, Int.negSucc 559, Int.ofNat 1311, Int.negSucc 834, Int.ofNat 268, Int.ofNat 24,
    Int.negSucc 92, Int.ofNat 67, Int.negSucc 30, Int.ofNat 9, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 302198847836, Int.negSucc 532087794924, Int.ofNat 345597077910, Int.negSucc 120989298362, Int.negSucc 57251083251, Int.ofNat 134948772705, Int.negSucc 108438181098, Int.ofNat 17948957431,
    Int.ofNat 78806554426, Int.negSucc 136292231003, Int.ofNat 138572668381, Int.negSucc 98454885536, Int.ofNat 43231092295, Int.ofNat 2256677278, Int.negSucc 25968323610, Int.ofNat 29343263017,
    Int.negSucc 21290559103, Int.ofNat 11007054546, Int.negSucc 3746022357, Int.ofNat 457675513, Int.ofNat 267510985, Int.negSucc 101570764, Int.negSucc 54380220, Int.ofNat 40755600,
    Int.ofNat 12383860, Int.negSucc 16928658, Int.negSucc 11143025, Int.ofNat 27600134, Int.negSucc 18167601, Int.negSucc 2552859, Int.ofNat 17891564, Int.negSucc 21264280,
    Int.ofNat 13455552, Int.ofNat 861875, Int.negSucc 14214021, Int.ofNat 17977598, Int.negSucc 9140253, Int.negSucc 5346347, Int.ofNat 14196021, Int.negSucc 10923361,
    Int.negSucc 286319, Int.ofNat 8847236, Int.negSucc 8521444, Int.ofNat 1413360, Int.ofNat 5110304, Int.negSucc 5560202, Int.ofNat 1263920, Int.ofNat 2744893,
    Int.negSucc 3290539, Int.ofNat 903013, Int.ofNat 1577028, Int.negSucc 1843460, Int.ofNat 310482, Int.ofNat 941073, Int.negSucc 802916, Int.negSucc 14878,
    Int.ofNat 432813, Int.negSucc 250972, Int.negSucc 52514, Int.ofNat 141463, Int.negSucc 54662, Int.negSucc 27674, Int.ofNat 35166, Int.negSucc 7042,
    Int.negSucc 10396, Int.ofNat 9243, Int.negSucc 2035, Int.negSucc 2122, Int.ofNat 2445, Int.negSucc 1304, Int.ofNat 334, Int.ofNat 102,
    Int.negSucc 191, Int.ofNat 148, Int.negSucc 87, Int.ofNat 43, Int.negSucc 18, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 487603424682, Int.negSucc 851702021411, Int.ofNat 533212406379, Int.negSucc 150132404307, Int.negSucc 151698876671, Int.ofNat 277267211730, Int.negSucc 218207167589, Int.ofNat 43352085493,
    Int.ofNat 145397730231, Int.negSucc 264624962000, Int.ofNat 281637411916, Int.negSucc 215619079741, Int.ofNat 114420651634, Int.negSucc 24688279361, Int.negSucc 28119216849, Int.ofNat 43067786784,
    Int.negSucc 34394147195, Int.ofNat 18718475146, Int.negSucc 6586225475, Int.ofNat 827008796, Int.ofNat 470503984, Int.negSucc 153447742, Int.negSucc 128735498, Int.ofNat 75529747,
    Int.ofNat 48994116, Int.negSucc 62717378, Int.ofNat 2725541, Int.ofNat 34839598, Int.negSucc 24890041, Int.ofNat 3258138, Int.ofNat 2371773, Int.ofNat 359263,
    Int.ofNat 4295703, Int.negSucc 14136451, Int.ofNat 14236409, Int.ofNat 160621, Int.negSucc 15613517, Int.ofNat 16769895, Int.negSucc 3024275, Int.negSucc 11561618,
    Int.ofNat 13514310, Int.negSucc 3470434, Int.negSucc 7238497, Int.ofNat 9177557, Int.negSucc 2624908, Int.negSucc 4414073, Int.ofNat 5496479, Int.negSucc 1555066,
    Int.negSucc 2487429, Int.ofNat 3149103, Int.negSucc 784117, Int.negSucc 1541918, Int.ofNat 1623316, Int.negSucc 141995, Int.negSucc 863880, Int.ofNat 613719,
    Int.ofNat 92514, Int.negSucc 359199, Int.ofNat 157535, Int.ofNat 83975, Int.negSucc 119351, Int.ofNat 28344, Int.ofNat 37547, Int.negSucc 36004,
    Int.ofNat 7960, Int.ofNat 8686, Int.negSucc 9037, Int.ofNat 3665, Int.negSucc 11, Int.negSucc 931, Int.ofNat 662, Int.negSucc 287,
    Int.ofNat 98, Int.negSucc 36, Int.ofNat 19, Int.negSucc 11, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_ccc6_p6 : List (List Int) := [
  [
    Int.ofNat 234988712669, Int.negSucc 402087273061, Int.ofNat 219053876668, Int.ofNat 23590092006, Int.negSucc 252945762101, Int.ofNat 402508296399, Int.negSucc 434349276513, Int.ofNat 351182606323,
    Int.negSucc 192893825367, Int.ofNat 18678516683, Int.ofNat 117159031554, Int.negSucc 184606032194, Int.ofNat 184280224546, Int.negSucc 139710435700, Int.ofNat 81728331708, Int.negSucc 34027033521,
    Int.ofNat 6378914818, Int.ofNat 3570148198, Int.negSucc 3731657723, Int.ofNat 1296288088, Int.ofNat 179036064, Int.negSucc 314751771, Int.negSucc 7902451, Int.ofNat 140880621,
    Int.negSucc 42904984, Int.negSucc 62590359, Int.ofNat 58593455, Int.ofNat 1191514, Int.negSucc 30251352, Int.ofNat 14524673, Int.ofNat 4703362, Int.negSucc 1478203,
    Int.negSucc 10321531, Int.ofNat 7563980, Int.ofNat 9152901, Int.negSucc 18913440, Int.ofNat 9399504, Int.ofNat 9147991, Int.negSucc 17470701, Int.ofNat 8463378,
    Int.ofNat 6622713, Int.negSucc 12572456, Int.ofNat 6017398, Int.ofNat 4359510, Int.negSucc 8162141, Int.ofNat 3515048, Int.ofNat 2868626, Int.negSucc 4785293,
    Int.ofNat 1919067, Int.ofNat 1795540, Int.negSucc 2720710, Int.ofNat 813381, Int.ofNat 1205162, Int.negSucc 1311149, Int.ofNat 116542, Int.ofNat 675188,
    Int.negSucc 461340, Int.negSucc 85380, Int.ofNat 288687, Int.negSucc 128401, Int.negSucc 61747, Int.ofNat 96948, Int.negSucc 33857, Int.negSucc 17413,
    Int.ofNat 22970, Int.negSucc 7963, Int.negSucc 2265, Int.ofNat 3276, Int.negSucc 910, Int.negSucc 539, Int.ofNat 589, Int.negSucc 174,
    Int.negSucc 97, Int.ofNat 150, Int.negSucc 105, Int.ofNat 52, Int.negSucc 20, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 683781147018, Int.ofNat 1191566114855, Int.negSucc 745590358554, Int.ofNat 231691059070, Int.ofNat 134091731105, Int.negSucc 228643375317, Int.ofNat 71118284766, Int.ofNat 206332882702,
    Int.negSucc 441072336017, Int.ofNat 523944171768, Int.negSucc 440135066933, Int.ofNat 254046793532, Int.negSucc 58568655614, Int.negSucc 76083622098, Int.ofNat 127372232583, Int.negSucc 114193626345,
    Int.ofNat 72755631843, Int.negSucc 33309777790, Int.ofNat 9446637755, Int.negSucc 366332916, Int.negSucc 807673434, Int.ofNat 8775007, Int.ofNat 283379523, Int.negSucc 51012335,
    Int.negSucc 128517786, Int.ofNat 73849416, Int.ofNat 40819498, Int.negSucc 61687529, Int.ofNat 9336266, Int.ofNat 25484187, Int.negSucc 12924583, Int.negSucc 9186984,
    Int.ofNat 6842428, Int.ofNat 10671162, Int.negSucc 14951835, Int.negSucc 634286, Int.ofNat 16415571, Int.negSucc 14319899, Int.negSucc 2037605, Int.ofNat 14115194,
    Int.negSucc 10641899, Int.negSucc 1857015, Int.ofNat 9745392, Int.negSucc 6755561, Int.negSucc 1659428, Int.ofNat 6117350, Int.negSucc 3672989, Int.negSucc 1316915,
    Int.ofNat 3576158, Int.negSucc 1892758, Int.negSucc 1002288, Int.ofNat 2001007, Int.negSucc 731019, Int.negSucc 765713, Int.ofNat 920336, Int.negSucc 122664,
    Int.negSucc 431847, Int.ofNat 327597, Int.ofNat 22063, Int.negSucc 172344, Int.ofNat 93470, Int.ofNat 17668, Int.negSucc 45777, Int.ofNat 17428,
    Int.ofNat 7001, Int.negSucc 8560, Int.ofNat 680, Int.ofNat 3518, Int.negSucc 2553, Int.ofNat 260, Int.ofNat 887, Int.negSucc 844,
    Int.ofNat 406, Int.negSucc 79, Int.negSucc 48, Int.ofNat 59, Int.negSucc 37, Int.ofNat 17, Int.negSucc 6, Int.ofNat 2
],
  [
    Int.negSucc 762708194355, Int.ofNat 1323271557248, Int.negSucc 796477909416, Int.ofNat 147213163542, Int.ofNat 391088593047, Int.negSucc 653353696190, Int.ofNat 602916375204, Int.negSucc 327672055125,
    Int.negSucc 17783198393, Int.ofNat 288848024879, Int.negSucc 407515449165, Int.ofNat 376799375711, Int.negSucc 256049603641, Int.ofNat 118655501690, Int.negSucc 16828674163, Int.negSucc 32197938766,
    Int.ofNat 39193623222, Int.negSucc 26018283579, Int.ofNat 10844632812, Int.negSucc 1927270549, Int.negSucc 730194803, Int.ofNat 421465400, Int.ofNat 175518346, Int.negSucc 214836547,
    Int.negSucc 12649168, Int.ofNat 115925940, Int.negSucc 46867255, Int.negSucc 39033822, Int.ofNat 43838515, Int.negSucc 534573, Int.negSucc 20891070, Int.ofNat 5076105,
    Int.ofNat 13923437, Int.negSucc 9195843, Int.negSucc 9479560, Int.ofNat 16576952, Int.negSucc 4623443, Int.negSucc 11182129, Int.ofNat 13698495, Int.negSucc 2488969,
    Int.negSucc 8717825, Int.ofNat 9239038, Int.negSucc 1157750, Int.negSucc 5888833, Int.ofNat 5541087, Int.negSucc 174473, Int.negSucc 3673407, Int.ofNat 2981302,
    Int.ofNat 180628, Int.negSucc 2194354, Int.ofNat 1518398, Int.ofNat 382267, Int.negSucc 1249288, Int.ofNat 588534, Int.ofNat 368329, Int.negSucc 564202,
    Int.ofNat 154595, Int.ofNat 194702, Int.negSucc 191850, Int.ofNat 20831, Int.ofNat 71925, Int.negSucc 43946, Int.negSucc 10907, Int.ofNat 25239,
    Int.negSucc 7178, Int.negSucc 9471, Int.ofNat 10769, Int.negSucc 3663, Int.negSucc 2072, Int.ofNat 3380, Int.negSucc 2114, Int.ofNat 611,
    Int.ofNat 178, Int.negSucc 352, Int.ofNat 262, Int.negSucc 140, Int.ofNat 61, Int.negSucc 22, Int.ofNat 7, Int.negSucc 2
],
  [
    Int.ofNat 158031787652, Int.negSucc 274667664298, Int.ofNat 177463131780, Int.negSucc 87895316326, Int.ofNat 64999721459, Int.negSucc 126015062085, Int.ofNat 236200351944, Int.negSucc 330890724201,
    Int.ofNat 354032494989, Int.negSucc 288511468614, Int.ofNat 161304777233, Int.negSucc 23913253370, Int.negSucc 76843685184, Int.ofNat 119670143288, Int.negSucc 111810426674, Int.ofNat 77153383427,
    Int.negSucc 39982844080, Int.ofNat 14294572740, Int.negSucc 2296669569, Int.negSucc 699436014, Int.ofNat 315193863, Int.ofNat 208420202, Int.negSucc 156787649, Int.negSucc 60769189,
    Int.ofNat 102927792, Int.negSucc 7748408, Int.negSucc 55687272, Int.ofNat 32338531, Int.ofNat 14391918, Int.negSucc 23325373, Int.ofNat 1328120, Int.ofNat 12326653,
    Int.negSucc 2837819, Int.negSucc 11208838, Int.ofNat 9651968, Int.ofNat 4265882, Int.negSucc 12910366, Int.ofNat 7261959, Int.ofNat 4828287, Int.negSucc 9976964,
    Int.ofNat 4559994, Int.ofNat 3702913, Int.negSucc 6383934, Int.ofNat 2398602, Int.ofNat 2667893, Int.negSucc 3631322, Int.ofNat 935336, Int.ofNat 1737673,
    Int.negSucc 1954360, Int.ofNat 256029, Int.ofNat 1136096, Int.negSucc 963890, Int.negSucc 82586, Int.ofNat 644447, Int.negSucc 356409, Int.negSucc 126391,
    Int.ofNat 254669, Int.negSucc 79859, Int.negSucc 81374, Int.ofNat 79734, Int.ofNat 5275, Int.negSucc 51538, Int.ofNat 31207, Int.ofNat 8225,
    Int.negSucc 24566, Int.ofNat 16002, Int.negSucc 1587, Int.negSucc 5673, Int.ofNat 5376, Int.negSucc 2405, Int.ofNat 199, Int.ofNat 565,
    Int.negSucc 514, Int.ofNat 271, Int.negSucc 99, Int.ofNat 22, Int.negSucc 0, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 532139670824, Int.negSucc 921640796392, Int.ofNat 555144562603, Int.negSucc 118254282529, Int.negSucc 218748545604, Int.ofNat 347347804649, Int.negSucc 262155703473, Int.ofNat 47871075640,
    Int.ofNat 174507235404, Int.negSucc 308892638188, Int.ofNat 320924202966, Int.negSucc 237240038694, Int.ofNat 116390590730, Int.negSucc 13137093717, Int.negSucc 44340946780, Int.ofNat 57068661680,
    Int.negSucc 43223180749, Int.ofNat 22752946665, Int.negSucc 7710359906, Int.ofNat 828870571, Int.ofNat 604709570, Int.negSucc 159226398, Int.negSucc 185169020, Int.ofNat 105577477,
    Int.ofNat 56275656, Int.negSucc 76412033, Int.ofNat 3974801, Int.ofNat 38957321, Int.negSucc 20460266, Int.negSucc 10929648, Int.ofNat 14328540, Int.ofNat 2514654,
    Int.negSucc 11400164, Int.ofNat 2729847, Int.ofNat 9218912, Int.negSucc 9470874, Int.negSucc 456926, Int.ofNat 8348847, Int.negSucc 6550869, Int.negSucc 1026621,
    Int.ofNat 5616887, Int.negSucc 3786861, Int.negSucc 938382, Int.ofNat 3326272, Int.negSucc 1821725, Int.negSucc 830873, Int.ofNat 1753797, Int.negSucc 714818,
    Int.negSucc 656191, Int.ofNat 938264, Int.negSucc 217509, Int.negSucc 468131, Int.ofNat 435448, Int.ofNat 6476, Int.negSucc 230116, Int.ofNat 118960,
    Int.ofNat 54739, Int.negSucc 92246, Int.ofNat 17728, Int.ofNat 53362, Int.negSucc 56195, Int.ofNat 11164, Int.ofNat 27295, Int.negSucc 31516,
    Int.ofNat 13249, Int.ofNat 3913, Int.negSucc 9250, Int.ofNat 6219, Int.negSucc 1786, Int.negSucc 583, Int.ofNat 987, Int.negSucc 609,
    Int.ofNat 227, Int.negSucc 38, Int.negSucc 14, Int.ofNat 15, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 329673075850, Int.negSucc 573842774476, Int.ofNat 349099779557, Int.negSucc 66490292224, Int.negSucc 177931948088, Int.ofNat 312465448413, Int.negSucc 314923399589, Int.ofNat 213974036606,
    Int.negSucc 69034500071, Int.negSucc 59084885278, Int.ofNat 132095848096, Int.negSucc 143182575195, Int.ofNat 110432326950, Int.negSucc 61651920782, Int.ofNat 19834041337, Int.ofNat 4318616470,
    Int.negSucc 11731941145, Int.ofNat 9402566380, Int.negSucc 4479534861, Int.ofNat 1002756158, Int.ofNat 255646016, Int.negSucc 227745962, Int.negSucc 40979125, Int.ofNat 105642373,
    Int.negSucc 20015029, Int.negSucc 44888398, Int.ofNat 32559155, Int.ofNat 6698630, Int.negSucc 19557732, Int.ofNat 4600415, Int.ofNat 9282409, Int.negSucc 6148827,
    Int.negSucc 5109847, Int.ofNat 8953220, Int.negSucc 2221058, Int.negSucc 5809660, Int.ofNat 6726464, Int.negSucc 1260459, Int.negSucc 3844337, Int.ofNat 3955303,
    Int.negSucc 566661, Int.negSucc 2077811, Int.ofNat 1903387, Int.negSucc 44044, Int.negSucc 1100636, Int.ofNat 679370, Int.ofNat 239846, Int.negSucc 582497,
    Int.ofNat 209120, Int.ofNat 273681, Int.negSucc 319556, Int.ofNat 4029, Int.ofNat 207636, Int.negSucc 103841, Int.negSucc 73999, Int.ofNat 106629,
    Int.negSucc 29084, Int.negSucc 43507, Int.ofNat 62808, Int.negSucc 36064, Int.negSucc 6741, Int.ofNat 31612, Int.negSucc 26114, Int.ofNat 6071,
    Int.ofNat 7407, Int.negSucc 8342, Int.ofNat 3443, Int.ofNat 260, Int.negSucc 1073, Int.ofNat 501, Int.ofNat 25, Int.negSucc 149,
    Int.ofNat 67, Int.ofNat 15, Int.negSucc 43, Int.ofNat 35, Int.negSucc 20, Int.ofNat 9, Int.negSucc 3, Int.ofNat 1
],
  [
    Int.negSucc 24826775312, Int.ofNat 37762963515, Int.negSucc 11706661625, Int.negSucc 6253162948, Int.negSucc 3509260445, Int.ofNat 44278913900, Int.negSucc 99867990706, Int.ofNat 143776499497,
    Int.negSucc 154351711708, Int.ofNat 126312305141, Int.negSucc 72157332234, Int.ofNat 13864711595, Int.ofNat 29008627339, Int.negSucc 47660943387, Int.ofNat 45112518281, Int.negSucc 31252742581,
    Int.ofNat 16155014714, Int.negSucc 5673760878, Int.ofNat 796249090, Int.ofNat 372854508, Int.negSucc 154565606, Int.negSucc 96423538, Int.ofNat 79773231, Int.ofNat 22360550,
    Int.negSucc 50318431, Int.ofNat 11018259, Int.ofNat 21458213, Int.negSucc 16094506, Int.negSucc 3979242, Int.ofNat 10052115, Int.negSucc 848138, Int.negSucc 7275053,
    Int.ofNat 4741457, Int.ofNat 3121617, Int.negSucc 6417785, Int.ofNat 2773905, Int.ofNat 2422237, Int.negSucc 3877273, Int.ofNat 1447602, Int.ofNat 1228964,
    Int.negSucc 1605999, Int.ofNat 398323, Int.ofNat 564657, Int.negSucc 390282, Int.negSucc 245433, Int.ofNat 316027, Int.ofNat 87596, Int.negSucc 368915,
    Int.ofNat 211344, Int.ofNat 171268, Int.negSucc 315016, Int.ofNat 100511, Int.ofNat 186889, Int.negSucc 207635, Int.ofNat 25170, Int.ofNat 92196,
    Int.negSucc 72985, Int.ofNat 22420, Int.negSucc 1296, Int.negSucc 6727, Int.ofNat 13538, Int.negSucc 12004, Int.ofNat 3929, Int.ofNat 833,
    Int.negSucc 2, Int.negSucc 1475, Int.ofNat 628, Int.ofNat 1171, Int.negSucc 1918, Int.ofNat 1389, Int.negSucc 478, Int.negSucc 117,
    Int.ofNat 291, Int.negSucc 234, Int.ofNat 130, Int.negSucc 56, Int.ofNat 19, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 348246842211, Int.ofNat 605481783362, Int.negSucc 370508627897, Int.ofNat 87023992676, Int.ofNat 138036402654, Int.negSucc 234572485411, Int.ofNat 195462784361, Int.negSucc 69811368659,
    Int.negSucc 68923051225, Int.ofNat 160130237503, Int.negSucc 179323121625, Int.ofNat 139101560285, Int.negSucc 72721021400, Int.ofNat 12934451791, Int.ofNat 22163423568, Int.negSucc 31570352439,
    Int.ofNat 24913771213, Int.negSucc 13580859409, Int.ofNat 4834943916, Int.negSucc 636044293, Int.negSucc 347470195, Int.ofNat 127285281, Int.ofNat 96643282, Int.negSucc 74052190,
    Int.negSucc 20176329, Int.ofNat 44471263, Int.negSucc 9773826, Int.negSucc 17519238, Int.ofNat 11968584, Int.ofNat 4963939, Int.negSucc 9134814, Int.ofNat 502669,
    Int.ofNat 6874490, Int.negSucc 5130672, Int.negSucc 1225727, Int.ofNat 4386821, Int.negSucc 2520016, Int.negSucc 675614, Int.ofNat 1628059, Int.negSucc 479532,
    Int.negSucc 462525, Int.ofNat 164182, Int.ofNat 525689, Int.negSucc 498425, Int.negSucc 262112, Int.ofNat 747534, Int.negSucc 403100, Int.negSucc 297577,
    Int.ofNat 602251, Int.negSucc 279302, Int.negSucc 232198, Int.ofNat 417904, Int.negSucc 160418, Int.negSucc 149908, Int.ofNat 177867, Int.negSucc 30941,
    Int.negSucc 41674, Int.ofNat 9148, Int.ofNat 20694, Int.negSucc 8273, Int.negSucc 11497, Int.ofNat 16038, Int.negSucc 11965, Int.ofNat 6809,
    Int.negSucc 901, Int.negSucc 4599, Int.ofNat 6653, Int.negSucc 4759, Int.ofNat 1444, Int.ofNat 799, Int.negSucc 1364, Int.ofNat 965,
    Int.negSucc 415, Int.ofNat 77, Int.ofNat 43, Int.negSucc 54, Int.ofNat 33, Int.negSucc 15, Int.ofNat 6, Int.negSucc 2
]
]

private def st_HH_ccc6_p7 : List (List Int) := [
  [
    Int.negSucc 53516707427, Int.ofNat 94427768434, Int.negSucc 58926167473, Int.ofNat 7583244386, Int.ofNat 48127228313, Int.negSucc 94297249440, Int.ofNat 118601221760, Int.negSucc 114964556710,
    Int.ofNat 86364869338, Int.negSucc 43826243134, Int.ofNat 1763374113, Int.ofNat 27985840493, Int.negSucc 40358503036, Int.ofNat 37600702699, Int.negSucc 26460829764, Int.ofNat 14111422043,
    Int.negSucc 5114004702, Int.ofNat 610203058, Int.ofNat 607143714, Int.negSucc 385915592, Int.ofNat 9657605, Int.ofNat 94915487, Int.negSucc 25101589, Int.negSucc 35078603,
    Int.ofNat 26953234, Int.ofNat 5686706, Int.negSucc 16657026, Int.ofNat 4776604, Int.ofNat 6709391, Int.negSucc 5151865, Int.negSucc 2545808, Int.ofNat 5296201,
    Int.negSucc 1266402, Int.negSucc 3345760, Int.ofNat 3567686, Int.negSucc 586319, Int.negSucc 1625211, Int.ofNat 1354278, Int.negSucc 45910, Int.negSucc 322946,
    Int.negSucc 291241, Int.ofNat 570725, Int.ofNat 11324, Int.negSucc 799032, Int.ofNat 798734, Int.ofNat 52872, Int.negSucc 766053, Int.ofNat 670108,
    Int.ofNat 10422, Int.negSucc 552703, Int.ofNat 482878, Int.ofNat 21, Int.negSucc 321356, Int.ofNat 210345, Int.ofNat 45637, Int.negSucc 109058,
    Int.ofNat 8966, Int.ofNat 56613, Int.negSucc 31093, Int.negSucc 14751, Int.ofNat 31837, Int.negSucc 25778, Int.ofNat 12094, Int.ofNat 2331,
    Int.negSucc 12099, Int.ofNat 13063, Int.negSucc 7141, Int.ofNat 344, Int.ofNat 3131, Int.negSucc 3166, Int.ofNat 1732, Int.negSucc 455,
    Int.negSucc 155, Int.ofNat 275, Int.negSucc 200, Int.ofNat 106, Int.negSucc 45, Int.ofNat 16, Int.negSucc 5, Int.ofNat 1
],
  [
    Int.ofNat 105984415064, Int.negSucc 183139978907, Int.ofNat 108951933506, Int.negSucc 20226196698, Int.negSucc 48586292935, Int.ofNat 75116721701, Int.negSucc 57606728296, Int.ofNat 12703568920,
    Int.ofNat 35023063645, Int.negSucc 65404191794, Int.ofNat 70461412935, Int.negSucc 54785446093, Int.ofNat 30027046574, Int.negSucc 7689012337, Int.negSucc 5789851114, Int.ofNat 9961542352,
    Int.negSucc 8181291122, Int.ofNat 4506876132, Int.negSucc 1585199625, Int.ofNat 183166170, Int.ofNat 126704900, Int.negSucc 36837634, Int.negSucc 39667193, Int.ofNat 25174970,
    Int.ofNat 10829972, Int.negSucc 17506746, Int.ofNat 2626756, Int.ofNat 7344986, Int.negSucc 3934331, Int.negSucc 2886992, Int.ofNat 3597069, Int.ofNat 721400,
    Int.negSucc 3677888, Int.ofNat 2329019, Int.ofNat 718185, Int.negSucc 1990431, Int.ofNat 1091340, Int.ofNat 94164, Int.negSucc 179611, Int.negSucc 293882,
    Int.ofNat 177631, Int.ofNat 525865, Int.negSucc 921861, Int.ofNat 405953, Int.ofNat 570781, Int.negSucc 953774, Int.ofNat 428454, Int.ofNat 400143,
    Int.negSucc 738489, Int.ofNat 362145, Int.ofNat 215190, Int.negSucc 424382, Int.ofNat 164221, Int.ofNat 142316, Int.negSucc 153393, Int.negSucc 15879,
    Int.ofNat 99175, Int.negSucc 47465, Int.negSucc 25005, Int.ofNat 48474, Int.negSucc 36022, Int.ofNat 14248, Int.ofNat 5815, Int.negSucc 17754,
    Int.ofNat 17367, Int.negSucc 8321, Int.negSucc 869, Int.ofNat 4887, Int.negSucc 4226, Int.ofNat 1954, Int.negSucc 253, Int.negSucc 400,
    Int.ofNat 415, Int.negSucc 245, Int.ofNat 105, Int.negSucc 34, Int.ofNat 7, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 11925254371, Int.ofNat 21861632623, Int.negSucc 17430779984, Int.ofNat 14091837412, Int.negSucc 14896418175, Int.ofNat 20223518052, Int.negSucc 27348617648, Int.ofNat 32021413528,
    Int.negSucc 30972478864, Int.ofNat 23738952671, Int.negSucc 12762027040, Int.ofNat 1882969272, Int.ofNat 5686832337, Int.negSucc 8707106618, Int.ofNat 7972155636, Int.negSucc 5366234477,
    Int.ofNat 2682239100, Int.negSucc 894048325, Int.ofNat 104612747, Int.ofNat 61494210, Int.negSucc 16481997, Int.negSucc 19083214, Int.ofNat 9651552, Int.ofNat 7499049,
    Int.negSucc 8471430, Int.negSucc 242429, Int.ofNat 4799135, Int.negSucc 2233237, Int.negSucc 1333969, Int.ofNat 1246057, Int.ofNat 1020297, Int.negSucc 1890236,
    Int.ofNat 387961, Int.ofNat 1443699, Int.negSucc 1700242, Int.ofNat 633500, Int.ofNat 328349, Int.negSucc 452197, Int.ofNat 219295, Int.negSucc 298220,
    Int.ofNat 567879, Int.negSucc 423588, Int.negSucc 224345, Int.ofNat 830366, Int.negSucc 729176, Int.negSucc 21506, Int.ofNat 683797, Int.negSucc 688761,
    Int.ofNat 127333, Int.ofNat 393564, Int.negSucc 436447, Int.ofNat 75292, Int.ofNat 222112, Int.negSucc 170332, Int.negSucc 48551, Int.ofNat 137117,
    Int.negSucc 59868, Int.negSucc 36323, Int.ofNat 65566, Int.negSucc 46867, Int.ofNat 16792, Int.ofNat 9416, Int.negSucc 24063, Int.ofNat 22520,
    Int.negSucc 10010, Int.negSucc 2140, Int.ofNat 7033, Int.negSucc 5638, Int.ofNat 2313, Int.negSucc 22, Int.negSucc 726, Int.ofNat 615,
    Int.negSucc 314, Int.ofNat 107, Int.negSucc 18, Int.negSucc 5, Int.ofNat 6, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 5026118138, Int.negSucc 9900424915, Int.ofNat 9526394160, Int.negSucc 9073295667, Int.ofNat 8539698243, Int.negSucc 7675981356, Int.ofNat 6115108248, Int.negSucc 3672472136,
    Int.ofNat 591579544, Int.ofNat 2467316221, Int.negSucc 4718650401, Int.ofNat 5642387372, Int.negSucc 5227171533, Int.ofNat 3926587592, Int.negSucc 2385099027, Int.ofNat 1123067043,
    Int.negSucc 361215565, Int.ofNat 42251762, Int.ofNat 22831512, Int.negSucc 6116166, Int.negSucc 6425082, Int.ofNat 2481708, Int.ofNat 3336951, Int.negSucc 2643461,
    Int.negSucc 1199492, Int.ofNat 2714164, Int.negSucc 1291916, Int.negSucc 290073, Int.ofNat 253463, Int.ofNat 472652, Int.negSucc 396059, Int.negSucc 569602,
    Int.ofNat 1306513, Int.negSucc 1014232, Int.ofNat 107194, Int.ofNat 561075, Int.negSucc 655611, Int.ofNat 454062, Int.negSucc 326283, Int.ofNat 191126,
    Int.ofNat 166522, Int.negSucc 595664, Int.ofNat 719185, Int.negSucc 282803, Int.negSucc 420023, Int.ofNat 752661, Int.negSucc 479763, Int.negSucc 123860,
    Int.ofNat 501392, Int.negSucc 357729, Int.negSucc 38852, Int.ofNat 271165, Int.negSucc 153726, Int.negSucc 88300, Int.ofNat 166033, Int.negSucc 64799,
    Int.negSucc 49618, Int.ofNat 82584, Int.negSucc 57424, Int.ofNat 18848, Int.ofNat 13632, Int.negSucc 30941, Int.ofNat 28134, Int.negSucc 11936,
    Int.negSucc 3502, Int.ofNat 9489, Int.negSucc 7345, Int.ofNat 2803, Int.ofNat 227, Int.negSucc 1125, Int.ofNat 874, Int.negSucc 410,
    Int.ofNat 113, Int.ofNat 1, Int.negSucc 23, Int.ofNat 16, Int.negSucc 7, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 453104523, Int.negSucc 964319516, Int.ofNat 1133351298, Int.negSucc 1402298732, Int.ofNat 1760788112, Int.negSucc 2192430160, Int.ofNat 2653515591, Int.negSucc 3056080448,
    Int.ofNat 3280022438, Int.negSucc 3220204877, Int.ofNat 2844425619, Int.negSucc 2222959257, Int.ofNat 1505561832, Int.negSucc 856533001, Int.ofNat 386831433, Int.negSucc 121452279,
    Int.ofNat 14554374, Int.ofNat 6803877, Int.negSucc 1570991, Int.negSucc 2257131, Int.ofNat 970944, Int.ofNat 684929, Int.negSucc 294515, Int.negSucc 870142,
    Int.ofNat 1012183, Int.negSucc 198890, Int.negSucc 515073, Int.ofNat 533064, Int.negSucc 277208, Int.ofNat 285318, Int.negSucc 480584, Int.ofNat 459598,
    Int.negSucc 4834, Int.negSucc 524356, Int.ofNat 734702, Int.negSucc 532299, Int.ofNat 154524, Int.ofNat 148999, Int.negSucc 360340, Int.ofNat 505718,
    Int.negSucc 513674, Int.ofNat 247162, Int.ofNat 225542, Int.negSucc 615932, Int.ofNat 577662, Int.negSucc 143224, Int.negSucc 335877, Int.ofNat 477687,
    Int.negSucc 203319, Int.negSucc 149489, Int.ofNat 278734, Int.negSucc 104821, Int.negSucc 131191, Int.ofNat 182104, Int.negSucc 59587, Int.negSucc 65674,
    Int.ofNat 98950, Int.negSucc 66631, Int.ofNat 19368, Int.ofNat 19084, Int.negSucc 38338, Int.ofNat 33735, Int.negSucc 13689, Int.negSucc 5064,
    Int.ofNat 12172, Int.negSucc 9245, Int.ofNat 3382, Int.ofNat 494, Int.negSucc 1588, Int.ofNat 1188, Int.negSucc 532, Int.ofNat 125,
    Int.ofNat 25, Int.negSucc 45, Int.ofNat 29, Int.negSucc 13, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1009207193, Int.ofNat 2015703164, Int.negSucc 2005637248, Int.ofNat 1982823134, Int.negSucc 1938778623, Int.ofNat 1862408605, Int.negSucc 1741010036, Int.ofNat 1564041889,
    Int.negSucc 1329435817, Int.ofNat 1050041016, Int.negSucc 754622192, Int.ofNat 480882046, Int.negSucc 262133479, Int.ofNat 115171417, Int.negSucc 35830310, Int.ofNat 4753312,
    Int.ofNat 1374541, Int.ofNat 50033, Int.negSucc 1065520, Int.ofNat 644033, Int.negSucc 128329, Int.ofNat 120810, Int.negSucc 252219, Int.ofNat 41439,
    Int.ofNat 391200, Int.negSucc 670028, Int.ofNat 638004, Int.negSucc 435325, Int.ofNat 271417, Int.negSucc 108623, Int.negSucc 130697, Int.ofNat 429381,
    Int.negSucc 607848, Int.ofNat 496241, Int.negSucc 163217, Int.negSucc 217575, Int.ofNat 466384, Int.negSucc 517935, Int.ofNat 411642, Int.negSucc 145630,
    Int.negSucc 212919, Int.ofNat 508947, Int.negSucc 567394, Int.ofNat 289832, Int.ofNat 153239, Int.negSucc 430583, Int.ofNat 373840, Int.negSucc 50822,
    Int.negSucc 236566, Int.ofNat 240704, Int.negSucc 31985, Int.negSucc 170500, Int.ofNat 182266, Int.negSucc 42717, Int.negSucc 84816, Int.ofNat 113803,
    Int.negSucc 73135, Int.ofNat 17203, Int.ofNat 26329, Int.negSucc 46111, Int.ofNat 38764, Int.negSucc 14775, Int.negSucc 6989, Int.ofNat 14987,
    Int.negSucc 11196, Int.ofNat 3972, Int.ofNat 787, Int.negSucc 2100, Int.ofNat 1545, Int.negSucc 678, Int.ofNat 142, Int.ofNat 51,
    Int.negSucc 72, Int.ofNat 45, Int.negSucc 21, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 418193964, Int.negSucc 827184174, Int.ofNat 799607985, Int.negSucc 753791644, Int.ofNat 690310347, Int.negSucc 610537395, Int.ofNat 517265861, Int.negSucc 415219104,
    Int.ofNat 311328885, Int.negSucc 214054792, Int.ofNat 131685860, Int.negSucc 69969135, Int.ofNat 30280555, Int.negSucc 9444463, Int.ofNat 1365621, Int.ofNat 285431,
    Int.negSucc 36399, Int.negSucc 131618, Int.negSucc 57576, Int.ofNat 241053, Int.negSucc 284981, Int.ofNat 271044, Int.negSucc 300768, Int.ofNat 342651,
    Int.negSucc 272625, Int.ofNat 115029, Int.ofNat 96082, Int.negSucc 231921, Int.ofNat 317305, Int.negSucc 341666, Int.ofNat 296090, Int.negSucc 160558,
    Int.negSucc 92748, Int.ofNat 335386, Int.negSucc 486430, Int.ofNat 453987, Int.negSucc 258934, Int.negSucc 7173, Int.ofNat 280036, Int.negSucc 455422,
    Int.ofNat 459476, Int.negSucc 272657, Int.negSucc 44552, Int.ofNat 319127, Int.negSucc 354010, Int.ofNat 176000, Int.ofNat 104778, Int.negSucc 250160,
    Int.ofNat 144303, Int.ofNat 50878, Int.negSucc 197839, Int.ofNat 164404, Int.negSucc 14135, Int.negSucc 106449, Int.ofNat 125725, Int.negSucc 75280,
    Int.ofNat 11260, Int.ofNat 35641, Int.negSucc 53892, Int.ofNat 42581, Int.negSucc 14692, Int.negSucc 9433, Int.ofNat 17824, Int.negSucc 13027,
    Int.ofNat 4475, Int.ofNat 1128, Int.negSucc 2645, Int.ofNat 1927, Int.negSucc 837, Int.ofNat 162, Int.ofNat 80, Int.negSucc 103,
    Int.ofNat 64, Int.negSucc 30, Int.ofNat 11, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 107658920, Int.ofNat 211541049, Int.negSucc 200464657, Int.ofNat 182793139, Int.negSucc 159742294, Int.ofNat 132953474, Int.negSucc 104490875, Int.ofNat 76608760,
    Int.negSucc 51553706, Int.ofNat 31094964, Int.negSucc 16228286, Int.ofNat 6859017, Int.negSucc 1999764, Int.ofNat 94524, Int.ofNat 327449, Int.negSucc 309373,
    Int.ofNat 289548, Int.negSucc 325072, Int.ofNat 339292, Int.negSucc 286973, Int.ofNat 206271, Int.negSucc 103345, Int.negSucc 2112, Int.ofNat 135861,
    Int.negSucc 264884, Int.ofNat 350894, Int.negSucc 368423, Int.ofNat 293997, Int.negSucc 170892, Int.negSucc 9289, Int.ofNat 194627, Int.negSucc 352192,
    Int.ofNat 426418, Int.negSucc 355126, Int.ofNat 176290, Int.ofNat 76691, Int.negSucc 295819, Int.ofNat 403719, Int.negSucc 376924, Int.ofNat 197644,
    Int.ofNat 49646, Int.negSucc 259177, Int.ofNat 331071, Int.negSucc 207722, Int.negSucc 29097, Int.ofNat 201877, Int.negSucc 219513, Int.ofNat 58532,
    Int.ofNat 142941, Int.negSucc 204833, Int.ofNat 127860, Int.ofNat 24342, Int.negSucc 128577, Int.ofNat 132600, Int.negSucc 71294, Int.ofNat 791,
    Int.ofNat 46788, Int.negSucc 60991, Int.ofNat 44503, Int.negSucc 13021, Int.negSucc 12479, Int.ofNat 20543, Int.negSucc 14553, Int.ofNat 4780,
    Int.ofNat 1539, Int.negSucc 3203, Int.ofNat 2312, Int.negSucc 998, Int.ofNat 182, Int.ofNat 112, Int.negSucc 137, Int.ofNat 86,
    Int.negSucc 40, Int.ofNat 15, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_HH_ccc6_p8 : List (List Int) := [
  [
    Int.ofNat 20214270, Int.negSucc 39483436, Int.ofNat 36721717, Int.negSucc 32453529, Int.ofNat 27097034, Int.negSucc 21224148, Int.ofNat 15397044, Int.negSucc 10172251,
    Int.ofNat 5931560, Int.negSucc 2887269, Int.ofNat 996281, Int.negSucc 45568, Int.negSucc 285177, Int.ofNat 303406, Int.negSucc 207499, Int.ofNat 109037,
    Int.ofNat 75, Int.negSucc 97655, Int.ofNat 215957, Int.negSucc 301792, Int.ofNat 374836, Int.negSucc 393231, Int.ofNat 376531, Int.negSucc 306464,
    Int.ofNat 183330, Int.negSucc 31378, Int.negSucc 146996, Int.ofNat 286172, Int.negSucc 386981, Int.ofNat 398545, Int.negSucc 327035, Int.ofNat 175157,
    Int.ofNat 34722, Int.negSucc 232634, Int.ofNat 369317, Int.negSucc 392672, Int.ofNat 287140, Int.negSucc 104420, Int.negSucc 105265, Int.ofNat 258974,
    Int.negSucc 282012, Int.ofNat 193152, Int.negSucc 6781, Int.negSucc 158856, Int.ofNat 194107, Int.negSucc 117228, Int.negSucc 59840, Int.ofNat 186459,
    Int.negSucc 174488, Int.ofNat 74354, Int.ofNat 68599, Int.negSucc 147600, Int.ofNat 131794, Int.negSucc 59742, Int.negSucc 14235, Int.ofNat 58879,
    Int.negSucc 66404, Int.ofNat 43878, Int.negSucc 9520, Int.negSucc 16083, Int.ofNat 22959, Int.negSucc 15592, Int.ofNat 4785, Int.ofNat 2041,
    Int.negSucc 3753, Int.ofNat 2673, Int.negSucc 1145, Int.ofNat 196, Int.ofNat 146, Int.negSucc 172, Int.ofNat 108, Int.negSucc 51,
    Int.ofNat 20, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2834210, Int.ofNat 5498175, Int.negSucc 4989957, Int.ofNat 4235499, Int.negSucc 3315138, Int.ofNat 2369448, Int.negSucc 1487772, Int.ofNat 779589,
    Int.negSucc 268255, Int.negSucc 21780, Int.ofNat 147302, Int.negSucc 143061, Int.ofNat 81226, Int.ofNat 12686, Int.negSucc 108327, Int.ofNat 200493,
    Int.negSucc 287450, Int.ofNat 348762, Int.negSucc 393987, Int.ofNat 384170, Int.negSucc 349840, Int.ofNat 249422, Int.negSucc 131809, Int.negSucc 30091,
    Int.ofNat 180832, Int.negSucc 314260, Int.ofNat 394539, Int.negSucc 392176, Int.ofNat 323151, Int.negSucc 165556, Int.negSucc 13561, Int.ofNat 201826,
    Int.negSucc 324433, Int.ofNat 353704, Int.negSucc 277908, Int.ofNat 118425, Int.ofNat 63257, Int.negSucc 198258, Int.ofNat 238613, Int.negSucc 169474,
    Int.ofNat 17084, Int.ofNat 115991, Int.negSucc 190603, Int.ofNat 132109, Int.ofNat 16027, Int.negSucc 143633, Int.ofNat 211704, Int.negSucc 139195,
    Int.negSucc 2839, Int.ofNat 112104, Int.negSucc 158687, Int.ofNat 120793, Int.negSucc 40146, Int.negSucc 32806, Int.ofNat 70351, Int.negSucc 68944,
    Int.ofNat 40226, Int.negSucc 4208, Int.negSucc 20028, Int.ofNat 24846, Int.negSucc 15982, Int.ofNat 4415, Int.ofNat 2639, Int.negSucc 4270,
    Int.ofNat 2984, Int.negSucc 1264, Int.ofNat 201, Int.ofNat 182, Int.negSucc 208, Int.ofNat 131, Int.negSucc 63, Int.ofNat 25,
    Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 416802, Int.negSucc 806819, Int.ofNat 738204, Int.negSucc 632612, Int.ofNat 514709, Int.negSucc 395198, Int.ofNat 296895, Int.negSucc 221163,
    Int.ofNat 177014, Int.negSucc 152069, Int.ofNat 144084, Int.negSucc 137499, Int.ofNat 129978, Int.negSucc 113547, Int.ofNat 88917, Int.negSucc 55004,
    Int.ofNat 11704, Int.ofNat 38111, Int.negSucc 93427, Int.ofNat 148127, Int.negSucc 195331, Int.ofNat 231089, Int.negSucc 240614, Int.ofNat 229990,
    Int.negSucc 179336, Int.ofNat 110883, Int.negSucc 11334, Int.negSucc 85173, Int.ofNat 173791, Int.negSucc 230733, Int.ofNat 234125, Int.negSucc 197139,
    Int.ofNat 101273, Int.ofNat 354, Int.negSucc 101094, Int.ofNat 153613, Int.negSucc 140638, Int.ofNat 78107, Int.ofNat 25486, Int.negSucc 106607,
    Int.ofNat 136837, Int.negSucc 91052, Int.negSucc 11991, Int.ofNat 127409, Int.negSucc 182379, Int.ofNat 159251, Int.negSucc 57903, Int.negSucc 71436,
    Int.ofNat 144297, Int.negSucc 156898, Int.ofNat 98210, Int.negSucc 13591, Int.negSucc 52735, Int.ofNat 79172, Int.negSucc 67509, Int.ofNat 33398,
    Int.ofNat 2574, Int.negSucc 23934, Int.ofNat 25959, Int.negSucc 15609, Int.ofNat 3639, Int.ofNat 3321, Int.negSucc 4722, Int.ofNat 3218,
    Int.negSucc 1340, Int.ofNat 190, Int.ofNat 221, Int.negSucc 243, Int.ofNat 154, Int.negSucc 74, Int.ofNat 30, Int.negSucc 10,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 183831, Int.ofNat 361547, Int.negSucc 353471, Int.ofNat 334834, Int.negSucc 317441, Int.ofNat 292082, Int.negSucc 270305, Int.ofNat 239869,
    Int.negSucc 211402, Int.ofNat 169823, Int.negSucc 126579, Int.ofNat 66460, Int.negSucc 3639, Int.negSucc 74379, Int.ofNat 151091, Int.negSucc 233800,
    Int.ofNat 306071, Int.negSucc 367246, Int.ofNat 405486, Int.negSucc 411469, Int.ofNat 385459, Int.negSucc 313248, Int.ofNat 214469, Int.negSucc 77406,
    Int.negSucc 58861, Int.ofNat 197361, Int.negSucc 294357, Int.ofNat 346895, Int.negSucc 334759, Int.ofNat 260681, Int.negSucc 148569, Int.ofNat 13670,
    Int.ofNat 91108, Int.negSucc 153096, Int.ofNat 142092, Int.negSucc 76180, Int.negSucc 18634, Int.ofNat 98561, Int.negSucc 122221, Int.ofNat 76040,
    Int.ofNat 28787, Int.negSucc 139636, Int.ofNat 213331, Int.negSucc 195076, Int.ofNat 104847, Int.ofNat 30146, Int.negSucc 142959, Int.ofNat 180331,
    Int.negSucc 150788, Int.ofNat 64826, Int.ofNat 16993, Int.negSucc 70901, Int.ofNat 83256, Int.negSucc 61403, Int.ofNat 23713, Int.ofNat 10178,
    Int.negSucc 27301, Int.ofNat 26070, Int.negSucc 14427, Int.ofNat 2480, Int.ofNat 4048, Int.negSucc 5079, Int.ofNat 3353, Int.negSucc 1361,
    Int.ofNat 162, Int.ofNat 261, Int.negSucc 276, Int.ofNat 174, Int.negSucc 85, Int.ofNat 34, Int.negSucc 12, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 18674, Int.negSucc 37819, Int.ofNat 33212, Int.negSucc 29893, Int.ofNat 21154, Int.negSucc 14374, Int.ofNat 1275, Int.ofNat 9467,
    Int.negSucc 27609, Int.ofNat 43322, Int.negSucc 66351, Int.ofNat 86749, Int.negSucc 111675, Int.ofNat 133275, Int.negSucc 153268, Int.ofNat 168570,
    Int.negSucc 173951, Int.ofNat 172534, Int.negSucc 154797, Int.ofNat 127916, Int.negSucc 87068, Int.ofNat 35549, Int.ofNat 13303, Int.negSucc 72799,
    Int.ofNat 102118, Int.negSucc 141056, Int.ofNat 129358, Int.negSucc 126496, Int.ofNat 84030, Int.negSucc 48275, Int.ofNat 20139, Int.ofNat 10318,
    Int.ofNat 12830, Int.negSucc 15792, Int.ofNat 61723, Int.negSucc 74339, Int.ofNat 64806, Int.negSucc 35325, Int.negSucc 47952, Int.ofNat 113314,
    Int.negSucc 172763, Int.ofNat 182698, Int.negSucc 134426, Int.ofNat 35150, Int.ofNat 51364, Int.negSucc 149361, Int.ofNat 162263, Int.negSucc 114697,
    Int.ofNat 64280, Int.ofNat 47121, Int.negSucc 83866, Int.ofNat 81017, Int.negSucc 50640, Int.ofNat 12009, Int.ofNat 17710, Int.negSucc 29599,
    Int.ofNat 25026, Int.negSucc 12476, Int.ofNat 1020, Int.ofNat 4763, Int.negSucc 5308, Int.ofNat 3374, Int.negSucc 1320, Int.ofNat 113,
    Int.ofNat 301, Int.negSucc 304, Int.ofNat 191, Int.negSucc 94, Int.ofNat 38, Int.negSucc 13, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 66161, Int.negSucc 130719, Int.ofNat 129607, Int.negSucc 124511, Int.ofNat 120615, Int.negSucc 110548, Int.ofNat 103067, Int.negSucc 86237,
    Int.ofNat 73919, Int.negSucc 48847, Int.ofNat 30515, Int.ofNat 2913, Int.negSucc 27257, Int.ofNat 66210, Int.negSucc 93647, Int.ofNat 130771,
    Int.negSucc 153809, Int.ofNat 177180, Int.negSucc 183876, Int.ofNat 180531, Int.negSucc 158783, Int.ofNat 123076, Int.negSucc 70129, Int.ofNat 13952,
    Int.ofNat 53036, Int.negSucc 97664, Int.ofNat 141362, Int.negSucc 138977, Int.ofNat 123785, Int.negSucc 69640, Int.negSucc 374, Int.ofNat 59053,
    Int.negSucc 123572, Int.ofNat 120648, Int.negSucc 109626, Int.ofNat 38047, Int.ofNat 41985, Int.negSucc 101818, Int.ofNat 152909, Int.negSucc 126319,
    Int.ofNat 79815, Int.negSucc 1531, Int.negSucc 72278, Int.ofNat 115462, Int.negSucc 109540, Int.ofNat 95409, Int.negSucc 38256, Int.negSucc 17540,
    Int.ofNat 38958, Int.negSucc 88759, Int.ofNat 71888, Int.negSucc 36096, Int.negSucc 426, Int.ofNat 24184, Int.negSucc 30379, Int.ofNat 22788,
    Int.negSucc 9892, Int.negSucc 609, Int.ofNat 5390, Int.negSucc 5382, Int.ofNat 3274, Int.negSucc 1219, Int.ofNat 46, Int.ofNat 341,
    Int.negSucc 327, Int.ofNat 204, Int.negSucc 100, Int.ofNat 41, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 16854, Int.negSucc 31385, Int.ofNat 39816, Int.negSucc 43966, Int.ofNat 58162, Int.negSucc 69155, Int.ofNat 88492, Int.negSucc 106334,
    Int.ofNat 129302, Int.negSucc 152924, Int.ofNat 176322, Int.negSucc 202609, Int.ofNat 220815, Int.negSucc 243741, Int.ofNat 248737, Int.negSucc 259456,
    Int.ofNat 242634, Int.negSucc 231725, Int.ofNat 188286, Int.negSucc 150914, Int.ofNat 86157, Int.negSucc 28825, Int.negSucc 37595, Int.ofNat 93698,
    Int.negSucc 132356, Int.ofNat 158760, Int.negSucc 148268, Int.ofNat 129777, Int.negSucc 79829, Int.ofNat 35376, Int.ofNat 9213, Int.negSucc 32387,
    Int.ofNat 27355, Int.ofNat 710, Int.negSucc 45652, Int.ofNat 90753, Int.negSucc 109653, Int.ofNat 98101, Int.negSucc 49055, Int.negSucc 32943,
    Int.ofNat 99795, Int.negSucc 161170, Int.ofNat 165685, Int.negSucc 124003, Int.ofNat 68269, Int.ofNat 21424, Int.negSucc 71099, Int.ofNat 96018,
    Int.negSucc 97946, Int.ofNat 56638, Int.negSucc 19445, Int.negSucc 12068, Int.ofNat 28706, Int.negSucc 29379, Int.ofNat 19475, Int.negSucc 6892,
    Int.negSucc 2245, Int.ofNat 5856, Int.negSucc 5281, Int.ofNat 3057, Int.negSucc 1062, Int.negSucc 34, Int.ofNat 377, Int.negSucc 344,
    Int.ofNat 212, Int.negSucc 105, Int.ofNat 43, Int.negSucc 15, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 116599, Int.ofNat 228015, Int.negSucc 236302, Int.ofNat 233779, Int.negSucc 244410, Int.ofNat 243013, Int.negSucc 253800, Int.ofNat 250969,
    Int.negSucc 258096, Int.ofNat 250469, Int.negSucc 248670, Int.ofNat 232796, Int.negSucc 216454, Int.ofNat 190286, Int.negSucc 155921, Int.ofNat 120990,
    Int.negSucc 70988, Int.ofNat 34250, Int.ofNat 19891, Int.negSucc 46685, Int.ofNat 85152, Int.negSucc 90820, Int.ofNat 94130, Int.negSucc 77631,
    Int.ofNat 42393, Int.negSucc 19978, Int.negSucc 28759, Int.ofNat 29912, Int.negSucc 47732, Int.ofNat 13303, Int.ofNat 25772, Int.negSucc 74138,
    Int.ofNat 138610, Int.negSucc 153782, Int.ofNat 169177, Int.negSucc 126831, Int.ofNat 58146, Int.ofNat 11726, Int.negSucc 99486, Int.ofNat 146280,
    Int.negSucc 160028, Int.ofNat 157741, Int.negSucc 106445, Int.ofNat 45923, Int.negSucc 10183, Int.negSucc 76811, Int.ofNat 86603, Int.negSucc 88000,
    Int.ofNat 90156, Int.negSucc 2857, Int.negSucc 21445, Int.ofNat 30665, Int.negSucc 26600, Int.ofNat 15354, Int.negSucc 3755, Int.negSucc 3716,
    Int.ofNat 6096, Int.negSucc 5003, Int.ofNat 2736, Int.negSucc 862, Int.negSucc 123, Int.ofNat 408, Int.negSucc 352, Int.ofNat 215,
    Int.negSucc 106, Int.ofNat 44, Int.negSucc 16, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_HH_ccc6_p9 : List (List Int) := [
  [
    Int.ofNat 99651, Int.negSucc 195940, Int.ofNat 197342, Int.negSucc 191290, Int.ofNat 190328, Int.negSucc 179864, Int.ofNat 175032, Int.negSucc 157843,
    Int.ofNat 146850, Int.negSucc 120876, Int.ofNat 101494, Int.negSucc 66423, Int.ofNat 38089, Int.ofNat 2626, Int.negSucc 36600, Int.ofNat 74075,
    Int.negSucc 104724, Int.ofNat 125289, Int.negSucc 138849, Int.ofNat 129432, Int.negSucc 113297, Int.ofNat 71931, Int.negSucc 25609, Int.negSucc 28357,
    Int.ofNat 83764, Int.negSucc 112021, Int.ofNat 138424, Int.negSucc 108875, Int.ofNat 78018, Int.negSucc 2010, Int.negSucc 69937, Int.ofNat 128764,
    Int.negSucc 178615, Int.ofNat 158464, Int.negSucc 131637, Int.ofNat 50080, Int.ofNat 30023, Int.negSucc 84317, Int.ofNat 130122, Int.negSucc 113231,
    Int.ofNat 83378, Int.negSucc 47217, Int.ofNat 3867, Int.ofNat 19805, Int.negSucc 16914, Int.ofNat 53091, Int.negSucc 39344, Int.ofNat 33884,
    Int.negSucc 38902, Int.negSucc 27460, Int.ofNat 29865, Int.negSucc 22324, Int.ofNat 10817, Int.negSucc 777, Int.negSucc 4871, Int.ofNat 6071,
    Int.negSucc 4560, Int.ofNat 2335, Int.negSucc 636, Int.negSucc 212, Int.ofNat 429, Int.negSucc 352, Int.ofNat 212, Int.negSucc 104,
    Int.ofNat 44, Int.negSucc 16, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 411, Int.ofNat 1613, Int.ofNat 3382, Int.negSucc 7185, Int.ofNat 16023, Int.negSucc 24770, Int.ofNat 36929, Int.negSucc 50590,
    Int.ofNat 64975, Int.negSucc 82536, Int.ofNat 96901, Int.negSucc 115596, Int.ofNat 126043, Int.negSucc 140827, Int.ofNat 141870, Int.negSucc 145866,
    Int.ofNat 131813, Int.negSucc 118684, Int.ofNat 86885, Int.negSucc 55448, Int.ofNat 10766, Int.ofNat 29935, Int.negSucc 72433, Int.ofNat 102377,
    Int.negSucc 121451, Int.ofNat 118971, Int.negSucc 100683, Int.ofNat 61404, Int.negSucc 15436, Int.negSucc 33630, Int.ofNat 72453, Int.negSucc 86677,
    Int.ofNat 84974, Int.negSucc 46713, Int.ofNat 9760, Int.ofNat 40221, Int.negSucc 67639, Int.ofNat 68913, Int.negSucc 55399, Int.ofNat 9492,
    Int.ofNat 20250, Int.negSucc 48199, Int.ofNat 51524, Int.negSucc 36992, Int.ofNat 16989, Int.negSucc 3770, Int.negSucc 8724, Int.ofNat 14183,
    Int.negSucc 12161, Int.ofNat 26570, Int.negSucc 17064, Int.ofNat 6308, Int.ofNat 1775, Int.negSucc 5607, Int.ofNat 5774, Int.negSucc 3983,
    Int.ofNat 1884, Int.negSucc 402, Int.negSucc 293, Int.ofNat 440, Int.negSucc 344, Int.ofNat 204, Int.negSucc 100, Int.ofNat 42,
    Int.negSucc 15, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 76625, Int.ofNat 149830, Int.negSucc 156333, Int.ofNat 155913, Int.negSucc 164696, Int.ofNat 166334, Int.negSucc 175547, Int.ofNat 177374,
    Int.negSucc 183942, Int.ofNat 183162, Int.negSucc 182863, Int.ofNat 176100, Int.negSucc 164313, Int.ofNat 148656, Int.negSucc 122173, Int.ofNat 97036,
    Int.negSucc 56888, Int.ofNat 26156, Int.ofNat 19681, Int.negSucc 46799, Int.ofNat 83372, Int.negSucc 95032, Int.ofNat 105976, Int.negSucc 94930,
    Int.ofNat 73712, Int.negSucc 45829, Int.ofNat 6014, Int.ofNat 18305, Int.negSucc 46166, Int.ofNat 45012, Int.negSucc 36624, Int.ofNat 8288,
    Int.ofNat 26429, Int.negSucc 55483, Int.ofNat 74658, Int.negSucc 72952, Int.ofNat 48868, Int.negSucc 14881, Int.negSucc 25462, Int.ofNat 60417,
    Int.negSucc 68077, Int.ofNat 74118, Int.negSucc 50219, Int.ofNat 24223, Int.negSucc 9227, Int.negSucc 25156, Int.ofNat 27399, Int.negSucc 32474,
    Int.ofNat 35385, Int.negSucc 11465, Int.ofNat 2256, Int.ofNat 3702, Int.negSucc 5876, Int.ofNat 5231, Int.negSucc 3315, Int.ofNat 1419,
    Int.negSucc 178, Int.negSucc 359, Int.ofNat 439, Int.negSucc 327, Int.ofNat 191, Int.negSucc 93, Int.ofNat 39, Int.negSucc 14,
    Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 83934, Int.negSucc 164579, Int.ofNat 168731, Int.negSucc 166001, Int.ofNat 170325, Int.negSucc 166933, Int.ofNat 169693, Int.negSucc 163626,
    Int.ofNat 162106, Int.negSucc 150928, Int.ofNat 141876, Int.negSucc 123575, Int.ofNat 104326, Int.negSucc 78767, Int.ofNat 49168, Int.negSucc 19832,
    Int.negSucc 15562, Int.ofNat 40706, Int.negSucc 71725, Int.ofNat 82092, Int.negSucc 95630, Int.ofNat 83951, Int.negSucc 71506, Int.ofNat 41956,
    Int.negSucc 9043, Int.negSucc 19345, Int.ofNat 50470, Int.negSucc 53592, Int.ofNat 56807, Int.negSucc 27413, Int.negSucc 2435, Int.ofNat 40336,
    Int.negSucc 74305, Int.ofNat 83264, Int.negSucc 82026, Int.ofNat 52892, Int.negSucc 13624, Int.negSucc 21497, Int.ofNat 54467, Int.negSucc 65617,
    Int.ofNat 57303, Int.negSucc 50430, Int.ofNat 25228, Int.negSucc 8006, Int.ofNat 3952, Int.ofNat 25857, Int.negSucc 21999, Int.ofNat 26536,
    Int.negSucc 31501, Int.negSucc 1005, Int.ofNat 4903, Int.negSucc 5700, Int.ofNat 4501, Int.negSucc 2609, Int.ofNat 971, Int.ofNat 18,
    Int.negSucc 405, Int.ofNat 425, Int.negSucc 304, Int.ofNat 174, Int.negSucc 85, Int.ofNat 36, Int.negSucc 13, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 45844, Int.ofNat 90042, Int.negSucc 91098, Int.ofNat 88610, Int.negSucc 88783, Int.ofNat 84714, Int.negSucc 83185, Int.ofNat 76468,
    Int.negSucc 72044, Int.ofNat 61649, Int.negSucc 53155, Int.ofNat 38742, Int.negSucc 25758, Int.ofNat 8594, Int.ofNat 7540, Int.negSucc 23801,
    Int.ofNat 39201, Int.negSucc 48722, Int.ofNat 57353, Int.negSucc 54369, Int.ofNat 50658, Int.negSucc 33935, Int.ofNat 17375, Int.ofNat 5445,
    Int.negSucc 26556, Int.ofNat 39881, Int.negSucc 50686, Int.ofNat 41229, Int.negSucc 31130, Int.ofNat 2775, Int.ofNat 21807, Int.negSucc 44858,
    Int.ofNat 61059, Int.negSucc 55586, Int.ofNat 45466, Int.negSucc 18052, Int.negSucc 8441, Int.ofNat 26414, Int.negSucc 39899, Int.ofNat 35237,
    Int.negSucc 24753, Int.ofNat 16835, Int.negSucc 4205, Int.negSucc 432, Int.negSucc 1999, Int.negSucc 13063, Int.ofNat 9299, Int.negSucc 12376,
    Int.ofNat 16241, Int.ofNat 5384, Int.negSucc 5154, Int.ofNat 3659, Int.negSucc 1917, Int.ofNat 570, Int.ofNat 177, Int.negSucc 429,
    Int.ofNat 400, Int.negSucc 275, Int.ofNat 155, Int.negSucc 75, Int.ofNat 31, Int.negSucc 12, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5006, Int.negSucc 9923, Int.ofNat 9083, Int.negSucc 7959, Int.ofNat 6237, Int.negSucc 3940, Int.ofNat 1370, Int.ofNat 2176,
    Int.negSucc 5473, Int.ofNat 10111, Int.negSucc 13761, Int.ofNat 18864, Int.negSucc 22066, Int.ofNat 26362, Int.negSucc 27824, Int.ofNat 29464,
    Int.negSucc 27663, Int.ofNat 24841, Int.negSucc 18796, Int.ofNat 11036, Int.negSucc 1498, Int.negSucc 8861, Int.ofNat 18527, Int.negSucc 26033,
    Int.ofNat 30613, Int.negSucc 29245, Int.ofNat 24939, Int.negSucc 13436, Int.ofNat 2110, Int.ofNat 12066, Int.negSucc 22109, Int.ofNat 26657,
    Int.negSucc 26935, Int.ofNat 17044, Int.negSucc 8088, Int.negSucc 5363, Int.ofNat 13280, Int.negSucc 14896, Int.ofNat 13853, Int.negSucc 4966,
    Int.negSucc 434, Int.ofNat 4297, Int.negSucc 4921, Int.ofNat 2171, Int.ofNat 1406, Int.ofNat 1222, Int.negSucc 98, Int.ofNat 1315,
    Int.negSucc 3077, Int.negSucc 4352, Int.ofNat 2788, Int.negSucc 1285, Int.ofNat 236, Int.ofNat 291, Int.negSucc 430, Int.ofNat 366,
    Int.negSucc 242, Int.ofNat 134, Int.negSucc 64, Int.ofNat 27, Int.negSucc 10, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 16701, Int.negSucc 32726, Int.ofNat 34070, Int.negSucc 34059, Int.ofNat 35873, Int.negSucc 36317, Int.ofNat 38168, Int.negSucc 38634,
    Int.ofNat 39822, Int.negSucc 39644, Int.ofNat 39221, Int.negSucc 37581, Int.ofNat 34535, Int.negSucc 30707, Int.ofNat 24371, Int.negSucc 18185,
    Int.ofNat 8869, Int.negSucc 1261, Int.negSucc 9157, Int.ofNat 15881, Int.negSucc 23989, Int.ofNat 26740, Int.negSucc 28864, Int.ofNat 25538,
    Int.negSucc 20248, Int.ofNat 11973, Int.negSucc 2320, Int.negSucc 5829, Int.ofNat 13057, Int.negSucc 14944, Int.ofNat 14263, Int.negSucc 8252,
    Int.ofNat 1418, Int.ofNat 6670, Int.negSucc 11184, Int.ofNat 12935, Int.negSucc 9401, Int.ofNat 3166, Int.ofNat 3371, Int.negSucc 10180,
    Int.ofNat 10573, Int.negSucc 10881, Int.ofNat 5839, Int.negSucc 1322, Int.negSucc 1002, Int.ofNat 4378, Int.negSucc 3450, Int.ofNat 3595,
    Int.negSucc 3335, Int.ofNat 1965, Int.negSucc 749, Int.negSucc 18, Int.ofNat 359, Int.negSucc 411, Int.ofNat 324, Int.negSucc 207,
    Int.ofNat 113, Int.negSucc 54, Int.ofNat 23, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 20211, Int.ofNat 39658, Int.negSucc 40744, Int.ofNat 40254, Int.negSucc 41463, Int.ofNat 40966, Int.negSucc 41840, Int.ofNat 40833,
    Int.negSucc 40664, Int.ofNat 38494, Int.negSucc 36422, Int.ofNat 32467, Int.negSucc 27747, Int.ofNat 21764, Int.negSucc 14237, Int.ofNat 6828,
    Int.ofNat 2510, Int.negSucc 9563, Int.ofNat 18273, Int.negSucc 22270, Int.ofNat 27004, Int.negSucc 25585, Int.ofNat 23834, Int.negSucc 17005,
    Int.ofNat 9433, Int.negSucc 917, Int.negSucc 7653, Int.ofNat 11864, Int.negSucc 15018, Int.ofNat 11374, Int.negSucc 6727, Int.negSucc 1532,
    Int.ofNat 8714, Int.negSucc 13449, Int.ofNat 14576, Int.negSucc 11201, Int.ofNat 4474, Int.ofNat 2634, Int.negSucc 8845, Int.ofNat 12436,
    Int.negSucc 10568, Int.ofNat 9403, Int.negSucc 3865, Int.ofNat 368, Int.ofNat 594, Int.negSucc 5012, Int.ofNat 3445, Int.negSucc 4142,
    Int.ofNat 4478, Int.negSucc 327, Int.negSucc 194, Int.ofNat 387, Int.negSucc 375, Int.ofNat 278, Int.negSucc 173, Int.ofNat 93,
    Int.negSucc 44, Int.ofNat 18, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_HH_ccc6_M : List (List Int) := st_HH_ccc6_p0 ++ st_HH_ccc6_p1 ++ st_HH_ccc6_p2 ++ st_HH_ccc6_p3 ++ st_HH_ccc6_p4 ++ st_HH_ccc6_p5 ++ st_HH_ccc6_p6 ++ st_HH_ccc6_p7 ++ st_HH_ccc6_p8 ++ st_HH_ccc6_p9
def st_HH_ccc6 : List (List Int) × Nat := (st_HH_ccc6_M, 231595765377668174)
private theorem cert_HH_ccc6_s0 :
    bsCheckConv80Slice (bsPrepC2 false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 0 (st_HH_ccc6).1 229867400827846822 = true := by decide +kernel
private theorem cert_HH_ccc6_s1 :
    bsCheckConv80Slice (bsPrepC2 false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 16 (st_HH_ccc6).1 737666376639488 = true := by decide +kernel
private theorem cert_HH_ccc6_s2 :
    bsCheckConv80Slice (bsPrepC2 false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 32 (st_HH_ccc6).1 797613549476 = true := by decide +kernel
private theorem cert_HH_ccc6_s3 :
    bsCheckConv80Slice (bsPrepC2 false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 48 (st_HH_ccc6).1 37738054429 = true := by decide +kernel
private theorem cert_HH_ccc6_s4 :
    bsCheckConv80Slice (bsPrepC2 false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 64 (st_HH_ccc6).1 6350239603 = true := by decide +kernel
private theorem cert_HH_ccc6_sj :
    bsCheckConv80Join (bsPrepC2 false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) st_HH_ccc6 229867400827846822 737666376639488 797613549476 37738054429 6350239603 = true := by decide +kernel

theorem cert_HH_ccc6 :
    bTube2DEq (fStageC2Chunk false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_HH_ccc6 = true :=
  cert_fStageC2Chunk_split5 false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs st_HH_ccc6
    229867400827846822 737666376639488 797613549476 37738054429 6350239603 cert_HH_ccc6_s0 cert_HH_ccc6_s1 cert_HH_ccc6_s2 cert_HH_ccc6_s3 cert_HH_ccc6_s4 cert_HH_ccc6_sj

end TruthMines.UnconditionalPrimeGaps

import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_C2b0

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_ccc5_p0 : List (List Int) := [
  [
    Int.negSucc 8911479222160, Int.ofNat 15897140260969, Int.negSucc 11007991158738, Int.ofNat 5272899454472, Int.negSucc 792053005246, Int.negSucc 1421357511239, Int.ofNat 1666258097903, Int.negSucc 960413282923,
    Int.ofNat 228357447871, Int.ofNat 132856685576, Int.negSucc 176680590155, Int.ofNat 101435663997, Int.negSucc 35906787023, Int.ofNat 7534885397, Int.negSucc 125162703, Int.negSucc 1122662953,
    Int.ofNat 1013543766, Int.negSucc 450516189, Int.negSucc 14006796, Int.ofNat 129043220, Int.negSucc 34199296, Int.negSucc 29729784, Int.ofNat 25783823, Int.ofNat 1509878,
    Int.negSucc 8187336, Int.negSucc 11557219, Int.ofNat 13139355, Int.negSucc 5624401, Int.negSucc 9774695, Int.ofNat 19625127, Int.negSucc 5932107, Int.negSucc 4721513,
    Int.ofNat 11665016, Int.negSucc 11062895, Int.negSucc 4999755, Int.ofNat 9799567, Int.negSucc 2374897, Int.negSucc 1559461, Int.ofNat 4793590, Int.negSucc 2795753,
    Int.negSucc 3828847, Int.ofNat 2694432, Int.ofNat 2144366, Int.negSucc 1332909, Int.negSucc 940127, Int.ofNat 429530, Int.ofNat 331365, Int.negSucc 96147,
    Int.negSucc 97610, Int.ofNat 21642, Int.ofNat 34835, Int.negSucc 7796, Int.negSucc 25742, Int.negSucc 5167, Int.ofNat 17252, Int.ofNat 13363,
    Int.negSucc 1886, Int.negSucc 7374, Int.negSucc 4715, Int.negSucc 916, Int.ofNat 1314, Int.ofNat 1364, Int.ofNat 667, Int.ofNat 180,
    Int.negSucc 60, Int.negSucc 91, Int.negSucc 62, Int.negSucc 32, Int.negSucc 12, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 14932368493449, Int.ofNat 27350496896092, Int.negSucc 20812719982662, Int.ofNat 12700994077092, Int.negSucc 5599564336897, Int.ofNat 1034293134102, Int.ofNat 912552406512, Int.negSucc 1132170799509,
    Int.ofNat 684009382802, Int.negSucc 243631315090, Int.ofNat 19338093802, Int.ofNat 41044159228, Int.negSucc 35617907610, Int.ofNat 18885342149, Int.negSucc 6602354217, Int.ofNat 258196115,
    Int.ofNat 1469267754, Int.negSucc 840626427, Int.negSucc 15541894, Int.ofNat 255443615, Int.negSucc 73239868, Int.negSucc 58057847, Int.ofNat 52424946, Int.ofNat 2482582,
    Int.negSucc 16557343, Int.negSucc 22736021, Int.ofNat 26261976, Int.negSucc 11687556, Int.negSucc 19020838, Int.ofNat 39343767, Int.negSucc 12252408, Int.negSucc 9221419,
    Int.ofNat 23178986, Int.negSucc 22320248, Int.negSucc 9662094, Int.ofNat 19640766, Int.negSucc 4923536, Int.negSucc 3086150, Int.ofNat 9595164, Int.negSucc 5621605,
    Int.negSucc 7624276, Int.ofNat 5398716, Int.ofNat 4276709, Int.negSucc 2664380, Int.negSucc 1889014, Int.ofNat 855658, Int.ofNat 676941, Int.negSucc 191122,
    Int.negSucc 206371, Int.ofNat 44944, Int.ofNat 75883, Int.negSucc 18762, Int.negSucc 53686, Int.negSucc 7598, Int.ofNat 34515, Int.ofNat 25576,
    Int.negSucc 3288, Int.negSucc 14804, Int.negSucc 9616, Int.negSucc 1597, Int.ofNat 2595, Int.ofNat 2702, Int.ofNat 1358, Int.ofNat 336,
    Int.negSucc 117, Int.negSucc 184, Int.negSucc 125, Int.negSucc 64, Int.negSucc 26, Int.negSucc 9, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 8008405874654, Int.ofNat 16213135648675, Int.negSucc 16277396781474, Int.ofNat 15129713262037, Int.negSucc 12164245625417, Int.ofNat 7883703644923, Int.negSucc 3604812140195, Int.ofNat 554486588240,
    Int.ofNat 843778445969, Int.negSucc 990256980721, Int.ofNat 604001399525, Int.negSucc 219546377555, Int.ofNat 22689923226, Int.ofNat 26801028737, Int.negSucc 18678658730, Int.ofNat 5274730475,
    Int.ofNat 279516013, Int.negSucc 718822888, Int.ofNat 19592453, Int.ofNat 248789448, Int.negSucc 85798597, Int.negSucc 53143548, Int.ofNat 54493701, Int.ofNat 413144,
    Int.negSucc 17148204, Int.negSucc 21496873, Int.ofNat 26352909, Int.negSucc 12936059, Int.negSucc 17519361, Int.ofNat 39498811, Int.negSucc 13427840, Int.negSucc 8431435,
    Int.ofNat 22776366, Int.negSucc 22964457, Int.negSucc 8689856, Int.ofNat 19726872, Int.negSucc 5411714, Int.negSucc 2876029, Int.ofNat 9573788, Int.negSucc 5838801,
    Int.negSucc 7466042, Int.ofNat 5527994, Int.ofNat 4183299, Int.negSucc 2721175, Int.negSucc 1869179, Int.ofNat 875479, Int.ofNat 687298, Int.negSucc 198179,
    Int.negSucc 219517, Int.ofNat 50124, Int.ofNat 83654, Int.negSucc 24354, Int.negSucc 56424, Int.negSucc 3143, Int.ofNat 34685, Int.ofNat 23744,
    Int.negSucc 2902, Int.negSucc 14940, Int.negSucc 9768, Int.negSucc 1190, Int.ofNat 2576, Int.ofNat 2658, Int.ofNat 1373, Int.ofNat 292,
    Int.negSucc 114, Int.negSucc 184, Int.negSucc 125, Int.negSucc 61, Int.negSucc 26, Int.negSucc 8, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 845550598999, Int.ofNat 347186692025, Int.negSucc 5184357424791, Int.ofNat 9874969744137, Int.negSucc 11789468760563, Int.ofNat 10207003570598, Int.negSucc 6427646676637, Int.ofNat 2549847514082,
    Int.negSucc 40323477198, Int.negSucc 860752630817, Int.ofNat 758665991187, Int.negSucc 373352678566, Int.ofNat 97841169662, Int.ofNat 6802144661, Int.negSucc 18431226063, Int.ofNat 7463566511,
    Int.negSucc 606676571, Int.negSucc 625094144, Int.ofNat 75152081, Int.ofNat 237061519, Int.negSucc 103542888, Int.negSucc 43437214, Int.ofNat 56946612, Int.negSucc 3720134,
    Int.negSucc 18026960, Int.negSucc 19290283, Int.ofNat 26591044, Int.negSucc 14864347, Int.negSucc 15098047, Int.ofNat 39515848, Int.negSucc 15386534, Int.negSucc 6918029,
    Int.ofNat 22132978, Int.negSucc 24094825, Int.negSucc 7083875, Int.ofNat 19761483, Int.negSucc 6186955, Int.negSucc 2321954, Int.ofNat 9447910, Int.negSucc 6400939,
    Int.negSucc 7084931, Int.ofNat 5885825, Int.ofNat 3921242, Int.negSucc 2897008, Int.negSucc 1758453, Int.ofNat 946367, Int.ofNat 654315, Int.negSucc 222269,
    Int.negSucc 211500, Int.ofNat 57796, Int.ofNat 81159, Int.negSucc 27690, Int.negSucc 55643, Int.negSucc 1083, Int.ofNat 35214, Int.ofNat 22938,
    Int.negSucc 3766, Int.negSucc 15099, Int.negSucc 9451, Int.negSucc 933, Int.ofNat 2649, Int.ofNat 2635, Int.ofNat 1325, Int.ofNat 263,
    Int.negSucc 123, Int.negSucc 184, Int.negSucc 123, Int.negSucc 59, Int.negSucc 25, Int.negSucc 8, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 8085058888242, Int.negSucc 13964563744317, Int.ofNat 8311000800938, Int.negSucc 1584830436408, Int.negSucc 3671711237850, Int.ofNat 5995190112566, Int.negSucc 5516643401480, Int.ofNat 3515349281955,
    Int.negSucc 1442670113392, Int.ofNat 140351699727, Int.ofNat 317862376260, Int.negSucc 286344271926, Int.ofNat 129943915397, Int.negSucc 26334099224, Int.negSucc 6336075023, Int.ofNat 5908258887,
    Int.negSucc 948410968, Int.negSucc 566018384, Int.ofNat 152609020, Int.ofNat 215065831, Int.negSucc 124763119, Int.negSucc 28061834, Int.ofNat 58595608, Int.negSucc 9951656,
    Int.negSucc 18693803, Int.negSucc 16052574, Int.ofNat 26708055, Int.negSucc 17379671, Int.negSucc 11658223, Int.ofNat 39177151, Int.negSucc 18004292, Int.negSucc 4643140,
    Int.ofNat 21086088, Int.negSucc 25581006, Int.negSucc 4801199, Int.ofNat 19660219, Int.negSucc 7202498, Int.negSucc 1460206, Int.ofNat 9167479, Int.negSucc 7219753,
    Int.negSucc 6461321, Int.ofNat 6400805, Int.ofNat 3492189, Int.negSucc 3154319, Int.negSucc 1564741, Int.ofNat 1053789, Int.ofNat 584864, Int.negSucc 259335,
    Int.negSucc 186611, Int.ofNat 67576, Int.ofNat 70545, Int.negSucc 29393, Int.negSucc 52078, Int.negSucc 738, Int.ofNat 36103, Int.ofNat 22779,
    Int.negSucc 5702, Int.negSucc 15212, Int.negSucc 8740, Int.negSucc 790, Int.ofNat 2806, Int.ofNat 2620, Int.ofNat 1220, Int.ofNat 245,
    Int.negSucc 142, Int.negSucc 184, Int.negSucc 118, Int.negSucc 58, Int.negSucc 23, Int.negSucc 8, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10973298725134, Int.negSucc 20887025298389, Int.ofNat 17751151315800, Int.negSucc 12863581032186, Int.ofNat 7132938990552, Int.negSucc 1945176877932, Int.negSucc 1465646186844, Int.ofNat 2691203694249,
    Int.negSucc 2281244214067, Int.ofNat 1244634264043, Int.negSucc 384067400551, Int.negSucc 22948292531, Int.ofNat 95617661732, Int.negSucc 49430667350, Int.ofNat 9239448583, Int.ofNat 2089368558,
    Int.negSucc 898050063, Int.negSucc 485590837, Int.ofNat 245762761, Int.ofNat 173089979, Int.negSucc 146934114, Int.negSucc 6213352, Int.ofNat 58083892, Int.negSucc 17848945,
    Int.negSucc 18451661, Int.negSucc 11918328, Int.ofNat 26238181, Int.negSucc 20280935, Int.negSucc 7050967, Int.ofNat 38236502, Int.negSucc 21104199, Int.negSucc 1642131,
    Int.ofNat 19419116, Int.negSucc 27201155, Int.negSucc 1762745, Int.ofNat 19296745, Int.negSucc 8440300, Int.negSucc 334229, Int.ofNat 8702836, Int.negSucc 8177460,
    Int.negSucc 5587140, Int.ofNat 6970202, Int.ofNat 2905262, Int.negSucc 3431446, Int.negSucc 1303384, Int.ofNat 1168140, Int.ofNat 493874, Int.negSucc 298019,
    Int.negSucc 156477, Int.ofNat 77375, Int.ofNat 58972, Int.negSucc 31401, Int.negSucc 48531, Int.ofNat 398, Int.ofNat 37316, Int.ofNat 22009,
    Int.negSucc 7954, Int.negSucc 15210, Int.negSucc 7925, Int.negSucc 562, Int.ofNat 2989, Int.ofNat 2576, Int.ofNat 1100, Int.ofNat 219,
    Int.negSucc 163, Int.negSucc 182, Int.negSucc 112, Int.negSucc 56, Int.negSucc 21, Int.negSucc 7, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 7202492731748, Int.negSucc 14926755093758, Int.ofNat 15760164657319, Int.negSucc 15348816799268, Int.ofNat 12672215279454, Int.negSucc 8155184420018, Int.ofNat 3385899998744, Int.ofNat 32162776250,
    Int.negSucc 1476637281256, Int.ofNat 1416416768841, Int.negSucc 773879466793, Int.ofNat 232037935829, Int.ofNat 5913408166, Int.negSucc 40869727635, Int.ofNat 16930873804, Int.negSucc 1402881370,
    Int.negSucc 713572489, Int.negSucc 326883918, Int.ofNat 333154859, Int.ofNat 102539359, Int.negSucc 163946631, Int.ofNat 22285637, Int.ofNat 53416063, Int.negSucc 26571787,
    Int.negSucc 16530606, Int.negSucc 7202493, Int.ofNat 24683237, Int.negSucc 23241502, Int.negSucc 1151854, Int.ofNat 36359045, Int.negSucc 24408096, Int.ofNat 1995409,
    Int.ofNat 16861219, Int.negSucc 28611870, Int.ofNat 2069309, Int.ofNat 18509173, Int.negSucc 9822269, Int.ofNat 939084, Int.ofNat 8010624, Int.negSucc 9050717,
    Int.negSucc 4482436, Int.ofNat 7414008, Int.ofNat 2208285, Int.negSucc 3628144, Int.negSucc 1020046, Int.ofNat 1246522, Int.ofNat 414775, Int.negSucc 325302,
    Int.negSucc 142183, Int.ofNat 87245, Int.ofNat 57379, Int.negSucc 38068, Int.negSucc 48539, Int.ofNat 6280, Int.ofNat 38409, Int.ofNat 18931,
    Int.negSucc 9347, Int.negSucc 15093, Int.negSucc 7401, Int.ofNat 42, Int.ofNat 3101, Int.ofNat 2464, Int.ofNat 1018, Int.ofNat 155,
    Int.negSucc 177, Int.negSucc 179, Int.negSucc 108, Int.negSucc 52, Int.negSucc 19, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 764320285952, Int.ofNat 313213083557, Int.ofNat 2678587454379, Int.negSucc 5859851417014, Int.ofNat 7622551235183, Int.negSucc 7233446842127, Int.ofNat 5146618863326, Int.negSucc 2556889371473,
    Int.ofNat 572479498690, Int.ofNat 367158981795, Int.negSucc 489080772639, Int.ofNat 276576084934, Int.negSucc 79124077235, Int.negSucc 2011658118, Int.ofNat 9977601986, Int.negSucc 1990831841,
    Int.negSucc 698045880, Int.negSucc 61375441, Int.ofNat 370663448, Int.ofNat 3682557, Int.negSucc 164233455, Int.ofNat 56299481, Int.ofNat 42153793, Int.negSucc 35085444,
    Int.negSucc 12490419, Int.negSucc 2474886, Int.ofNat 21861232, Int.negSucc 25616917, Int.ofNat 5871932, Int.ofNat 33060768, Int.negSucc 27626130, Int.ofNat 6253597,
    Int.ofNat 13339051, Int.negSucc 29522741, Int.ofNat 6605817, Int.ofNat 17052902, Int.negSucc 11266082, Int.ofNat 2486742, Int.ofNat 7052121, Int.negSucc 9906863,
    Int.negSucc 3119586, Int.ofNat 7781410, Int.ofNat 1369666, Int.negSucc 3782465, Int.negSucc 684232, Int.ofNat 1313691, Int.ofNat 323914, Int.negSucc 353455,
    Int.negSucc 127839, Int.ofNat 100565, Int.ofNat 56436, Int.negSucc 48095, Int.negSucc 47892, Int.ofNat 14560, Int.ofNat 38547, Int.ofNat 14851,
    Int.negSucc 10346, Int.negSucc 14988, Int.negSucc 6832, Int.ofNat 842, Int.ofNat 3139, Int.ofNat 2323, Int.ofNat 939, Int.ofNat 71,
    Int.negSucc 183, Int.negSucc 175, Int.negSucc 103, Int.negSucc 46, Int.negSucc 18, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc5_p1 : List (List Int) := [
  [
    Int.negSucc 5864011880280, Int.ofNat 10954456638001, Int.negSucc 8710814661303, Int.ofNat 5348335625668, Int.negSucc 1646812123879, Int.negSucc 1352904940098, Int.ofNat 2866570309693, Int.negSucc 2827070453986,
    Int.ofNat 1858918955008, Int.negSucc 786876305414, Int.ofNat 119412804492, Int.ofNat 99705092916, Int.negSucc 82518692351, Int.ofNat 25490015396, Int.negSucc 726822028, Int.negSucc 874151405,
    Int.negSucc 715095215, Int.ofNat 240943231, Int.ofNat 314298717, Int.negSucc 100839926, Int.negSucc 134733658, Int.ofNat 89904657, Int.ofNat 21411114, Int.negSucc 41615492,
    Int.negSucc 6054694, Int.ofNat 1669548, Int.ofNat 17892802, Int.negSucc 26789491, Int.ofNat 13540817, Int.ofNat 27853668, Int.negSucc 30239530, Int.ofNat 11104659,
    Int.ofNat 8723763, Int.negSucc 29607126, Int.ofNat 11642887, Int.ofNat 14687576, Int.negSucc 12506459, Int.ofNat 4359786, Int.ofNat 5637277, Int.negSucc 10704082,
    Int.negSucc 1383706, Int.ofNat 8028497, Int.ofNat 318757, Int.negSucc 3873693, Int.negSucc 250710, Int.ofNat 1363566, Int.ofNat 192713, Int.negSucc 379829,
    Int.negSucc 96469, Int.ofNat 113448, Int.ofNat 47470, Int.negSucc 56739, Int.negSucc 43704, Int.ofNat 21710, Int.ofNat 37989, Int.ofNat 11037,
    Int.negSucc 11857, Int.negSucc 14725, Int.negSucc 5895, Int.ofNat 1544, Int.ofNat 3170, Int.ofNat 2176, Int.ofNat 821, Int.negSucc 2,
    Int.negSucc 192, Int.negSucc 171, Int.negSucc 96, Int.negSucc 41, Int.negSucc 16, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 5794166071312, Int.ofNat 11628562775711, Int.negSucc 11373953208412, Int.ofNat 10078884361035, Int.negSucc 7416400366487, Int.ofNat 3941277296874, Int.negSucc 793631257262, Int.negSucc 1086930275115,
    Int.ofNat 1537996347654, Int.negSucc 1100331579696, Int.ofNat 481818986730, Int.negSucc 92688703200, Int.negSucc 31479569478, Int.ofNat 27523775993, Int.negSucc 6508427501, Int.ofNat 45391845,
    Int.negSucc 502037772, Int.ofNat 453770630, Int.ofNat 164190997, Int.negSucc 174594886, Int.negSucc 74016750, Int.ofNat 111604004, Int.negSucc 8799325, Int.negSucc 42685153,
    Int.ofNat 2479375, Int.ofNat 4283433, Int.ofNat 12972644, Int.negSucc 26128794, Int.ofNat 21168216, Int.ofNat 20480210, Int.negSucc 31594465, Int.ofNat 16227092,
    Int.ofNat 2982593, Int.negSucc 28434320, Int.ofNat 16865759, Int.ofNat 11248680, Int.negSucc 13321662, Int.ofNat 6505794, Int.ofNat 3719582, Int.negSucc 11348403,
    Int.ofNat 706490, Int.ofNat 8101682, Int.negSucc 934933, Int.negSucc 3886293, Int.ofNat 288735, Int.ofNat 1395994, Int.ofNat 7490, Int.negSucc 405635,
    Int.negSucc 37091, Int.ofNat 124565, Int.ofNat 24249, Int.negSucc 61171, Int.negSucc 33668, Int.ofNat 25417, Int.ofNat 36635, Int.ofNat 8350,
    Int.negSucc 14344, Int.negSucc 14203, Int.negSucc 4398, Int.ofNat 1958, Int.ofNat 3228, Int.ofNat 2037, Int.ofNat 637, Int.negSucc 46,
    Int.negSucc 206, Int.negSucc 164, Int.negSucc 86, Int.negSucc 37, Int.negSucc 13, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1504962544768, Int.ofNat 3562933148087, Int.negSucc 4858518839233, Int.ofNat 6025376642198, Int.negSucc 6219565666917, Int.ofNat 5151089001586, Int.negSucc 3245821199917, Int.ofNat 1323040218102,
    Int.negSucc 45417705786, Int.negSucc 429057641151, Int.ofNat 375004539591, Int.negSucc 170318375229, Int.ofNat 34108306328, Int.ofNat 6211870727, Int.negSucc 4375697849, Int.negSucc 54255257,
    Int.negSucc 9641513, Int.ofNat 462849734, Int.negSucc 33025435, Int.negSucc 183917931, Int.ofNat 4637595, Int.ofNat 109554385, Int.negSucc 43824040, Int.negSucc 34640850,
    Int.ofNat 11523860, Int.ofNat 4484133, Int.ofNat 7665481, Int.negSucc 23267507, Int.ofNat 27856352, Int.ofNat 11022573, Int.negSucc 30892987, Int.ofNat 21043312,
    Int.negSucc 3932262, Int.negSucc 25476496, Int.ofNat 21845632, Int.ofNat 6661097, Int.negSucc 13341834, Int.ofNat 8633354, Int.ofNat 1164574, Int.negSucc 11460246,
    Int.ofNat 3140889, Int.ofNat 7709224, Int.negSucc 2344230, Int.negSucc 3648834, Int.ofNat 893238, Int.ofNat 1326431, Int.negSucc 202426, Int.negSucc 395034,
    Int.ofNat 29686, Int.ofNat 122351, Int.negSucc 139, Int.negSucc 60763, Int.negSucc 23838, Int.ofNat 28381, Int.ofNat 35459, Int.ofNat 4824,
    Int.negSucc 16919, Int.negSucc 13046, Int.negSucc 2861, Int.ofNat 2290, Int.ofNat 3289, Int.ofNat 1840, Int.ofNat 448, Int.negSucc 80,
    Int.negSucc 221, Int.negSucc 154, Int.negSucc 76, Int.negSucc 33, Int.negSucc 10, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2926263375608, Int.negSucc 5407014112756, Int.ofNat 4094198914422, Int.negSucc 2092822686358, Int.negSucc 111058547307, Int.ofNat 1822106256195, Int.negSucc 2517822683634, Int.ofNat 2192623864870,
    Int.negSucc 1326941440388, Int.ofNat 506316321682, Int.negSucc 46984541765, Int.negSucc 78117030160, Int.ofNat 52199314437, Int.negSucc 13970845018, Int.ofNat 1095172649, Int.negSucc 587017210,
    Int.ofNat 443434751, Int.ofNat 257668819, Int.negSucc 178602567, Int.negSucc 118530800, Int.ofNat 70784235, Int.ofNat 77138571, Int.negSucc 73283304, Int.negSucc 15196680,
    Int.ofNat 18013627, Int.ofNat 1736384, Int.ofNat 2772335, Int.negSucc 18040177, Int.ofNat 32594958, Int.ofNat 42153, Int.negSucc 27504976, Int.ofNat 24563098,
    Int.negSucc 11645438, Int.negSucc 20185733, Int.ofNat 25933383, Int.ofNat 1036468, Int.negSucc 12374892, Int.ofNat 10351047, Int.negSucc 1789360, Int.negSucc 10710466,
    Int.ofNat 5585181, Int.ofNat 6673621, Int.negSucc 3670984, Int.negSucc 3091649, Int.ofNat 1436626, Int.ofNat 1137121, Int.negSucc 379182, Int.negSucc 349806,
    Int.ofNat 78959, Int.ofNat 113902, Int.negSucc 16429, Int.negSucc 62058, Int.negSucc 15639, Int.ofNat 34349, Int.ofNat 32869, Int.negSucc 552,
    Int.negSucc 18163, Int.negSucc 11530, Int.negSucc 1606, Int.ofNat 2811, Int.ofNat 3221, Int.ofNat 1574, Int.ofNat 303, Int.negSucc 132,
    Int.negSucc 225, Int.negSucc 141, Int.negSucc 67, Int.negSucc 28, Int.negSucc 8, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3680457835824, Int.negSucc 7356757021486, Int.ofNat 7112597230406, Int.negSucc 6175288565586, Int.ofNat 4371508217507, Int.negSucc 2097552128433, Int.ofNat 112070293538, Int.ofNat 989232263684,
    Int.negSucc 1146900830923, Int.ofNat 761840388674, Int.negSucc 314400031481, Int.ofNat 55701083520, Int.ofNat 19170638878, Int.negSucc 14946164633, Int.ofNat 3552807083, Int.negSucc 705421910,
    Int.ofNat 564264531, Int.negSucc 7385460, Int.negSucc 204798994, Int.negSucc 19290180, Int.ofNat 95487924, Int.ofNat 24949762, Int.negSucc 84313855, Int.ofNat 12211892,
    Int.ofNat 17423509, Int.negSucc 3090396, Int.negSucc 98332, Int.negSucc 10762042, Int.ofNat 34124716, Int.negSucc 11567792, Int.negSucc 21156671, Int.ofNat 25964928,
    Int.negSucc 19332012, Int.negSucc 12402420, Int.ofNat 28252925, Int.negSucc 5402279, Int.negSucc 10109633, Int.ofNat 11457546, Int.negSucc 5053987, Int.negSucc 9019120,
    Int.ofNat 7879472, Int.ofNat 4977630, Int.negSucc 4822778, Int.negSucc 2211159, Int.ofNat 1888653, Int.ofNat 824821, Int.negSucc 519017, Int.negSucc 266853,
    Int.ofNat 112808, Int.ofNat 96766, Int.negSucc 26339, Int.negSucc 63124, Int.negSucc 8293, Int.ofNat 41998, Int.ofNat 28595, Int.negSucc 7206,
    Int.negSucc 18026, Int.negSucc 9719, Int.negSucc 606, Int.ofNat 3460, Int.ofNat 3004, Int.ofNat 1262, Int.ofNat 202, Int.negSucc 199,
    Int.negSucc 215, Int.negSucc 126, Int.negSucc 60, Int.negSucc 22, Int.negSucc 7, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1125916022163, Int.negSucc 2533976791929, Int.ofNat 3197004400094, Int.negSucc 3787772234743, Int.ofNat 3840677638534, Int.negSucc 3170777397102, Int.ofNat 2003267646458, Int.negSucc 819454030294,
    Int.ofNat 28668949006, Int.ofNat 264548880208, Int.negSucc 230122342092, Int.ofNat 104933005886, Int.negSucc 23496191134, Int.negSucc 637169213, Int.ofNat 1175596675, Int.negSucc 87323869,
    Int.ofNat 364193522, Int.negSucc 199040095, Int.negSucc 128073850, Int.ofNat 63719107, Int.ofNat 75213367, Int.negSucc 26719317, Int.negSucc 71656971, Int.ofNat 38637878,
    Int.ofNat 7536293, Int.negSucc 6857453, Int.ofNat 86443, Int.negSucc 2791711, Int.ofNat 31384174, Int.negSucc 22279417, Int.negSucc 11930106, Int.ofNat 24368476,
    Int.negSucc 25789508, Int.negSucc 2385078, Int.ofNat 27817065, Int.negSucc 11991077, Int.negSucc 6413958, Int.ofNat 11564621, Int.negSucc 8255547, Int.negSucc 6337579,
    Int.ofNat 9632885, Int.ofNat 2711867, Int.negSucc 5577855, Int.negSucc 1099171, Int.ofNat 2167702, Int.ofNat 446490, Int.negSucc 608262, Int.negSucc 174054,
    Int.ofNat 139284, Int.ofNat 80525, Int.negSucc 39805, Int.negSucc 63627, Int.ofNat 3832, Int.ofNat 47798, Int.ofNat 21349, Int.negSucc 12788,
    Int.negSucc 17125, Int.negSucc 7957, Int.ofNat 588, Int.ofNat 3940, Int.ofNat 2656, Int.ofNat 980, Int.ofNat 92, Int.negSucc 252,
    Int.negSucc 197, Int.negSucc 113, Int.negSucc 51, Int.negSucc 17, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1700430202763, Int.ofNat 3173613517111, Int.negSucc 2462985656818, Int.ofNat 1291668988490, Int.ofNat 87909200567, Int.negSucc 1215634101615, Int.ofNat 1699155798903, Int.negSucc 1494465043087,
    Int.ofNat 912634364703, Int.negSucc 354996066030, Int.ofNat 41182361701, Int.ofNat 46930845540, Int.negSucc 33544321028, Int.ofNat 10541187776, Int.negSucc 2048876705, Int.ofNat 644482634,
    Int.ofNat 6486346, Int.negSucc 248654580, Int.ofNat 6199086, Int.ofNat 91406989, Int.ofNat 22895118, Int.negSucc 57416492, Int.negSucc 38316121, Int.ofNat 53788467,
    Int.negSucc 10046957, Int.negSucc 5956305, Int.ofNat 3001988, Int.ofNat 3942677, Int.ofNat 24171114, Int.negSucc 30186082, Int.negSucc 722859, Int.ofNat 19346133,
    Int.negSucc 29562372, Int.ofNat 8905754, Int.ofNat 23848434, Int.negSucc 17832895, Int.negSucc 1307252, Int.ofNat 10481494, Int.negSucc 11122093, Int.negSucc 2877437,
    Int.ofNat 10674302, Int.ofNat 100202, Int.negSucc 5901457, Int.ofNat 133047, Int.ofNat 2300918, Int.ofNat 31241, Int.negSucc 680627, Int.negSucc 66829,
    Int.ofNat 179347, Int.ofNat 52899, Int.negSucc 64599, Int.negSucc 53314, Int.ofNat 20796, Int.ofNat 46286, Int.ofNat 13244, Int.negSucc 15937,
    Int.negSucc 16712, Int.negSucc 5866, Int.ofNat 2117, Int.ofNat 3921, Int.ofNat 2320, Int.ofNat 737, Int.negSucc 57, Int.negSucc 261,
    Int.negSucc 183, Int.negSucc 99, Int.negSucc 41, Int.negSucc 13, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2310330440121, Int.ofNat 4632919290164, Int.negSucc 4510009650249, Int.ofNat 3938881791819, Int.negSucc 2795467930462, Int.ofNat 1338764553766, Int.negSucc 67804560557, Int.negSucc 630083496685,
    Int.ofNat 722064564648, Int.negSucc 472660580216, Int.ofNat 190749847948, Int.negSucc 31838429750, Int.negSucc 12323798094, Int.ofNat 9304591600, Int.negSucc 2590888590, Int.ofNat 715812341,
    Int.negSucc 242561704, Int.negSucc 139258991, Int.ofNat 110358055, Int.ofNat 47051950, Int.negSucc 25472659, Int.negSucc 54205514, Int.ofNat 770506, Int.ofNat 49595400,
    Int.negSucc 28368561, Int.ofNat 2661479, Int.ofNat 6116130, Int.ofNat 7291174, Int.ofNat 13601680, Int.negSucc 33280579, Int.ofNat 11043466, Int.ofNat 10762821,
    Int.negSucc 29455841, Int.ofNat 20051179, Int.ofNat 16051422, Int.negSucc 21542579, Int.ofNat 4819146, Int.ofNat 7550161, Int.negSucc 13090442, Int.ofNat 1526352,
    Int.ofNat 10561512, Int.negSucc 2877466, Int.negSucc 5523331, Int.ofNat 1499972, Int.ofNat 2143027, Int.negSucc 439838, Int.negSucc 661928, Int.ofNat 66012,
    Int.ofNat 195366, Int.ofNat 12400, Int.negSucc 82438, Int.negSucc 35632, Int.ofNat 35607, Int.ofNat 40996, Int.ofNat 5177, Int.negSucc 18211,
    Int.negSucc 15844, Int.negSucc 3362, Int.ofNat 3456, Int.ofNat 3610, Int.ofNat 1996, Int.ofNat 491, Int.negSucc 198, Int.negSucc 242,
    Int.negSucc 172, Int.negSucc 83, Int.negSucc 30, Int.negSucc 11, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc5_p2 : List (List Int) := [
  [
    Int.negSucc 523168274957, Int.ofNat 1206946102010, Int.negSucc 1608676847234, Int.ofNat 2035225147989, Int.negSucc 2221764734011, Int.ofNat 2001911940043, Int.negSucc 1425774320353, Int.ofNat 735904534627,
    Int.negSucc 199548022223, Int.negSucc 61777697932, Int.ofNat 104192635734, Int.negSucc 58650483689, Int.ofNat 17322827965, Int.negSucc 2078947419, Int.ofNat 46355550, Int.ofNat 42621174,
    Int.negSucc 195397489, Int.ofNat 10751419, Int.ofNat 115587290, Int.negSucc 24102124, Int.negSucc 36694167, Int.negSucc 30105918, Int.ofNat 27430781, Int.ofNat 29183016,
    Int.negSucc 37381840, Int.ofNat 17006832, Int.ofNat 5189591, Int.ofNat 6911179, Int.ofNat 2360764, Int.negSucc 30328598, Int.ofNat 20748685, Int.negSucc 632512,
    Int.negSucc 24263732, Int.ofNat 29024380, Int.ofNat 4947545, Int.negSucc 21902036, Int.ofNat 10824378, Int.ofNat 2825345, Int.negSucc 13296163, Int.ofNat 6292800,
    Int.ofNat 8864147, Int.negSucc 5737748, Int.negSucc 4276979, Int.ofNat 2759080, Int.ofNat 1636045, Int.negSucc 880405, Int.negSucc 529649, Int.ofNat 201235,
    Int.ofNat 175538, Int.negSucc 34839, Int.negSucc 86031, Int.negSucc 13740, Int.ofNat 44716, Int.ofNat 34088, Int.negSucc 2397, Int.negSucc 20433,
    Int.negSucc 13732, Int.negSucc 597, Int.ofNat 4178, Int.ofNat 3262, Int.ofNat 1643, Int.ofNat 216, Int.negSucc 276, Int.negSucc 225,
    Int.negSucc 157, Int.negSucc 65, Int.negSucc 23, Int.negSucc 9, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1185460610300, Int.negSucc 2267160904899, Int.ofNat 1906846183076, Int.negSucc 1230588547751, Int.ofNat 330133442077, Int.ofNat 514346979072, Int.negSucc 996967691356, Int.ofNat 1007391437947,
    Int.negSucc 695711183554, Int.ofNat 327773352688, Int.negSucc 85989576595, Int.negSucc 5805736895, Int.ofNat 15523741177, Int.negSucc 6469890964, Int.ofNat 1620856762, Int.negSucc 416867031,
    Int.negSucc 19471947, Int.ofNat 76474528, Int.ofNat 55897274, Int.negSucc 66668327, Int.negSucc 15981603, Int.negSucc 6965154, Int.ofNat 36231199, Int.ofNat 3091373,
    Int.negSucc 32248489, Int.ofNat 30641552, Int.negSucc 1827234, Int.ofNat 4762011, Int.negSucc 6888859, Int.negSucc 22088315, Int.ofNat 25933469, Int.negSucc 12619162,
    Int.negSucc 13841031, Int.ofNat 33435693, Int.negSucc 8073636, Int.negSucc 17965229, Int.ofNat 15491978, Int.negSucc 3407045, Int.negSucc 11219216, Int.ofNat 10824691,
    Int.ofNat 5452879, Int.negSucc 8073070, Int.negSucc 2122605, Int.ofNat 3729291, Int.ofNat 738735, Int.negSucc 1227830, Int.negSucc 245188, Int.ofNat 315452,
    Int.ofNat 94716, Int.negSucc 74952, Int.negSucc 63905, Int.ofNat 3090, Int.ofNat 45465, Int.ofNat 29756, Int.negSucc 10393, Int.negSucc 23073,
    Int.negSucc 9365, Int.ofNat 1819, Int.ofNat 4086, Int.ofNat 3135, Int.ofNat 1163, Int.negSucc 61, Int.negSucc 264, Int.negSucc 232,
    Int.negSucc 128, Int.negSucc 48, Int.negSucc 19, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1462768700629, Int.negSucc 2957200705390, Int.ofNat 2942321996693, Int.negSucc 2657113218990, Int.ofNat 1987751715249, Int.negSucc 1070566214444, Int.ofNat 219631316498, Int.ofNat 294623225225,
    Int.negSucc 417758207016, Int.ofNat 297597342633, Int.negSucc 130789653935, Int.ofNat 28225307934, Int.ofNat 4380209163, Int.negSucc 5180124082, Int.ofNat 1677413711, Int.negSucc 439592781,
    Int.ofNat 89581997, Int.ofNat 63622850, Int.negSucc 9198358, Int.negSucc 68192412, Int.ofNat 16320892, Int.ofNat 3762467, Int.ofNat 30330744, Int.negSucc 18305599,
    Int.negSucc 13932046, Int.ofNat 36023178, Int.negSucc 13643630, Int.ofNat 3897759, Int.negSucc 12660884, Int.negSucc 10634081, Int.ofNat 24845540, Int.negSucc 22128617,
    Int.ofNat 803414, Int.ofNat 31020667, Int.negSucc 20453767, Int.negSucc 9656651, Int.ofNat 16994514, Int.negSucc 9760609, Int.negSucc 6309922, Int.ofNat 13580506,
    Int.ofNat 450245, Int.negSucc 8833654, Int.ofNat 699029, Int.ofNat 3864953, Int.negSucc 378970, Int.negSucc 1245766, Int.ofNat 93656, Int.ofNat 321231,
    Int.ofNat 7999, Int.negSucc 83949, Int.negSucc 44955, Int.ofNat 15315, Int.ofNat 48840, Int.ofNat 21597, Int.negSucc 19703, Int.negSucc 22099,
    Int.negSucc 4562, Int.ofNat 3227, Int.ofNat 4020, Int.ofNat 2838, Int.ofNat 613, Int.negSucc 221, Int.negSucc 249, Int.negSucc 231,
    Int.negSucc 93, Int.negSucc 37, Int.negSucc 15, Int.negSucc 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 30776422816, Int.negSucc 167432629186, Int.ofNat 471817133983, Int.negSucc 900015976879, Int.ofNat 1280147621703, Int.negSucc 1410110274787, Int.ofNat 1204239459202, Int.negSucc 771469342594,
    Int.ofNat 331971170226, Int.negSucc 51354686642, Int.negSucc 48580055453, Int.ofNat 45528102418, Int.negSucc 19861815833, Int.ofNat 5231592697, Int.negSucc 1008706381, Int.ofNat 129385683,
    Int.ofNat 50554097, Int.ofNat 16364828, Int.negSucc 49952023, Int.negSucc 32352056, Int.ofNat 40087325, Int.negSucc 2722903, Int.ofNat 18749427, Int.negSucc 26522564,
    Int.ofNat 9602711, Int.ofNat 27535327, Int.negSucc 24603320, Int.ofNat 6610450, Int.negSucc 15255594, Int.ofNat 738873, Int.ofNat 17872807, Int.negSucc 25570924,
    Int.ofNat 16270750, Int.ofNat 20721377, Int.negSucc 28879041, Int.ofNat 1767495, Int.ofNat 14543698, Int.negSucc 14592703, Int.ofNat 419824, Int.ofNat 13592310,
    Int.negSucc 4894844, Int.negSucc 7691052, Int.ofNat 3410213, Int.ofNat 3134529, Int.negSucc 1380206, Int.negSucc 977707, Int.ofNat 377840, Int.ofNat 257972,
    Int.negSucc 60832, Int.negSucc 83412, Int.negSucc 27834, Int.ofNat 31174, Int.ofNat 48877, Int.ofNat 8069, Int.negSucc 26272, Int.negSucc 18011,
    Int.negSucc 619, Int.ofNat 4126, Int.ofNat 3941, Int.ofNat 2231, Int.ofNat 156, Int.negSucc 291, Int.negSucc 252, Int.negSucc 203,
    Int.negSucc 65, Int.negSucc 29, Int.negSucc 10, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 949079252864, Int.ofNat 1862331100247, Int.negSucc 1695594763976, Int.ofNat 1293678429263, Int.negSucc 655833932767, Int.negSucc 43186964166, Int.ofNat 547328103056, Int.negSucc 703646470325,
    Int.ofNat 563601065773, Int.negSucc 312274937259, Int.ofNat 113091932770, Int.negSucc 18262415471, Int.negSucc 5166647645, Int.ofNat 4066757827, Int.negSucc 1304443721, Int.ofNat 330005819,
    Int.negSucc 32278708, Int.negSucc 16279770, Int.negSucc 47152820, Int.ofNat 15760636, Int.ofNat 33822899, Int.negSucc 15937795, Int.ofNat 14434894, Int.negSucc 22944739,
    Int.ofNat 26427194, Int.ofNat 7176573, Int.negSucc 27291923, Int.ofNat 11824976, Int.negSucc 16646173, Int.ofNat 9989860, Int.ofNat 7635236, Int.negSucc 21601871,
    Int.ofNat 27890061, Int.ofNat 3988653, Int.negSucc 29935705, Int.ofNat 13869760, Int.ofNat 7476370, Int.negSucc 16285066, Int.ofNat 8099659, Int.ofNat 10224410,
    Int.negSucc 9618372, Int.negSucc 4479728, Int.ofNat 5460771, Int.ofNat 1494153, Int.negSucc 2043578, Int.negSucc 397565, Int.ofNat 534565, Int.ofNat 107368,
    Int.negSucc 87285, Int.negSucc 64091, Int.negSucc 22160, Int.ofNat 48067, Int.ofNat 48290, Int.negSucc 11226, Int.negSucc 29411, Int.negSucc 10173,
    Int.ofNat 1409, Int.ofNat 4479, Int.ofNat 4110, Int.ofNat 1193, Int.negSucc 115, Int.negSucc 260, Int.negSucc 305, Int.negSucc 133,
    Int.negSucc 52, Int.negSucc 23, Int.negSucc 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 789585108742, Int.ofNat 1617586759484, Int.negSucc 1673276490953, Int.ofNat 1613517110565, Int.negSucc 1339389933902, Int.ofNat 876421555002, Int.negSucc 372641760411, Int.negSucc 756804781,
    Int.ofNat 163415584648, Int.negSucc 157956732253, Int.ofNat 86926610345, Int.negSucc 28392972564, Int.ofNat 3421498557, Int.ofNat 1227432329, Int.negSucc 672046748, Int.ofNat 227425249,
    Int.negSucc 78876159, Int.negSucc 8225884, Int.negSucc 21491866, Int.ofNat 40786243, Int.ofNat 5415084, Int.negSucc 15223813, Int.ofNat 15685448, Int.negSucc 16950001,
    Int.ofNat 31074499, Int.negSucc 15758395, Int.negSucc 18258679, Int.ofNat 14635431, Int.negSucc 17310877, Int.ofNat 16534818, Int.negSucc 2761589, Int.negSucc 11212025,
    Int.ofNat 30983709, Int.negSucc 14709531, Int.negSucc 21728439, Int.ofNat 22531486, Int.negSucc 2763477, Int.negSucc 13373505, Int.ofNat 14243473, Int.ofNat 3875970,
    Int.negSucc 11908077, Int.negSucc 25224, Int.ofNat 5987790, Int.negSucc 470774, Int.negSucc 2091322, Int.ofNat 199424, Int.ofNat 525978, Int.negSucc 8936,
    Int.negSucc 99694, Int.negSucc 63426, Int.ofNat 3849, Int.ofNat 66594, Int.ofNat 28928, Int.negSucc 26478, Int.negSucc 24432, Int.negSucc 5071,
    Int.ofNat 3006, Int.ofNat 5331, Int.ofNat 3211, Int.ofNat 406, Int.negSucc 180, Int.negSucc 327, Int.negSucc 273, Int.negSucc 82,
    Int.negSucc 46, Int.negSucc 12, Int.negSucc 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 156226326021, Int.negSucc 244104488635, Int.ofNat 29511555593, Int.ofNat 314993864256, Int.negSucc 681688456630, Int.ofNat 900082726993, Int.negSucc 860466929370, Int.ofNat 606572736259,
    Int.negSucc 296104872731, Int.ofNat 72657838767, Int.ofNat 22094715522, Int.negSucc 32072704096, Int.ofNat 16404298951, Int.negSucc 5029788495, Int.ofNat 1054858773, Int.negSucc 139776623,
    Int.negSucc 49471195, Int.ofNat 21876046, Int.negSucc 4450377, Int.ofNat 39439077, Int.negSucc 20267315, Int.negSucc 193360, Int.ofNat 12048326, Int.negSucc 11321253,
    Int.ofNat 25395190, Int.negSucc 32215594, Int.negSucc 890879, Int.ofNat 11258841, Int.negSucc 15813397, Int.ofNat 20302838, Int.negSucc 10787134, Int.ofNat 1549668,
    Int.ofNat 23913875, Int.negSucc 28851564, Int.negSucc 5770369, Int.ofNat 24093555, Int.negSucc 13613551, Int.negSucc 5818448, Int.ofNat 17228983, Int.negSucc 4168340,
    Int.negSucc 11256140, Int.ofNat 4715112, Int.ofNat 5009214, Int.negSucc 2403247, Int.negSucc 1637250, Int.ofNat 782555, Int.ofNat 418574, Int.negSucc 150474,
    Int.negSucc 111232, Int.negSucc 28289, Int.ofNat 36664, Int.ofNat 60288, Int.ofNat 7415, Int.negSucc 31721, Int.negSucc 19756, Int.negSucc 540,
    Int.ofNat 5266, Int.ofNat 4837, Int.ofNat 2121, Int.ofNat 22, Int.negSucc 323, Int.negSucc 330, Int.negSucc 206, Int.negSucc 59,
    Int.negSucc 32, Int.negSucc 6, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 942834462916, Int.negSucc 1872016485966, Int.ofNat 1753344421628, Int.negSucc 1391630429950, Int.ofNat 772509855512, Int.negSucc 80772177601, Int.negSucc 418666362094, Int.ofNat 578996272229,
    Int.negSucc 460028270218, Int.ofNat 242235602162, Int.negSucc 75164510166, Int.ofNat 1498693875, Int.ofNat 11510011746, Int.negSucc 6160960388, Int.ofNat 1787456803, Int.negSucc 375471528,
    Int.ofNat 26798622, Int.ofNat 36656030, Int.negSucc 5111919, Int.ofNat 26185015, Int.negSucc 31951714, Int.ofNat 19052223, Int.ofNat 1123304, Int.negSucc 5545603,
    Int.ofNat 12215414, Int.negSucc 36019680, Int.ofNat 18327692, Int.ofNat 556312, Int.negSucc 9902844, Int.ofNat 20676261, Int.negSucc 15624846, Int.ofNat 12673654,
    Int.ofNat 8784222, Int.negSucc 32824036, Int.ofNat 12908182, Int.ofNat 16142384, Int.negSucc 20505786, Int.ofNat 5522808, Int.ofNat 14486333, Int.negSucc 12107255,
    Int.negSucc 6580941, Int.ofNat 8445142, Int.ofNat 2100080, Int.negSucc 3677568, Int.negSucc 484130, Int.ofNat 1105912, Int.ofNat 108251, Int.negSucc 219566,
    Int.negSucc 72550, Int.negSucc 4362, Int.ofNat 61047, Int.ofNat 49592, Int.negSucc 17550, Int.negSucc 31848, Int.negSucc 11085, Int.ofNat 2033,
    Int.ofNat 6588, Int.ofNat 4267, Int.ofNat 685, Int.negSucc 59, Int.negSucc 385, Int.negSucc 364, Int.negSucc 92, Int.negSucc 64,
    Int.negSucc 17, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc5_p3 : List (List Int) := [
  [
    Int.ofNat 192398294179, Int.negSucc 433705201214, Int.ofNat 577914644833, Int.negSucc 779747887641, Int.ofNat 934173864260, Int.negSucc 919535981163, Int.ofNat 702736042924, Int.negSucc 380726487255,
    Int.ofNat 103218733565, Int.ofNat 41964361901, Int.negSucc 69007608578, Int.ofNat 43675194672, Int.negSucc 17195447044, Int.ofNat 4509896058, Int.negSucc 804741263, Int.ofNat 53569274,
    Int.ofNat 36739537, Int.ofNat 12300247, Int.negSucc 7746571, Int.ofNat 14007441, Int.negSucc 26894067, Int.ofNat 31577894, Int.negSucc 16329811, Int.ofNat 798757,
    Int.negSucc 2046269, Int.negSucc 24810978, Int.ofNat 29274279, Int.negSucc 13789585, Int.ofNat 1907504, Int.ofNat 15986153, Int.negSucc 16650235, Int.ofNat 18370143,
    Int.negSucc 8895337, Int.negSucc 24048275, Int.ofNat 26512401, Int.ofNat 967581, Int.negSucc 19259124, Int.ofNat 16065848, Int.ofNat 5806363, Int.negSucc 16267837,
    Int.ofNat 842632, Int.ofNat 9285905, Int.negSucc 1657659, Int.negSucc 3638302, Int.ofNat 821592, Int.ofNat 1041366, Int.negSucc 207013, Int.negSucc 237031,
    Int.negSucc 27740, Int.ofNat 43184, Int.ofNat 68262, Int.ofNat 16741, Int.negSucc 28738, Int.negSucc 24680, Int.negSucc 7163, Int.ofNat 6004,
    Int.ofNat 7391, Int.ofNat 1982, Int.ofNat 229, Int.negSucc 91, Int.negSucc 582, Int.negSucc 210, Int.negSucc 57, Int.negSucc 63,
    Int.ofNat 3, Int.negSucc 4, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 215285789791, Int.ofNat 409560939940, Int.negSucc 336329636104, Int.ofNat 194588529589, Int.ofNat 5469261207, Int.negSucc 208121134739, Int.ofNat 335680491995, Int.negSucc 344067248099,
    Int.ofNat 256741621018, Int.negSucc 141441587986, Int.ofNat 55255163853, Int.negSucc 13518056209, Int.ofNat 1149015989, Int.ofNat 428416731, Int.negSucc 190982038, Int.ofNat 31829656,
    Int.ofNat 41451968, Int.negSucc 18374280, Int.ofNat 4467474, Int.ofNat 1811029, Int.negSucc 13393167, Int.ofNat 27612085, Int.negSucc 31226861, Int.ofNat 11309611,
    Int.negSucc 12596253, Int.negSucc 6347407, Int.ofNat 26275877, Int.negSucc 22759044, Int.ofNat 16645809, Int.ofNat 4719237, Int.negSucc 14029473, Int.ofNat 17939553,
    Int.negSucc 21833702, Int.negSucc 6064204, Int.ofNat 28688417, Int.negSucc 15560856, Int.negSucc 8890347, Int.ofNat 21549118, Int.negSucc 6781876, Int.negSucc 14864254,
    Int.ofNat 9109871, Int.ofNat 6830371, Int.negSucc 5434767, Int.negSucc 2259438, Int.ofNat 2149104, Int.ofNat 563656, Int.negSucc 612181, Int.negSucc 134720,
    Int.ofNat 102489, Int.ofNat 40970, Int.ofNat 28964, Int.ofNat 10454, Int.negSucc 29387, Int.negSucc 28107, Int.ofNat 2344, Int.ofNat 11134,
    Int.ofNat 3252, Int.ofNat 1109, Int.ofNat 523, Int.negSucc 799, Int.negSucc 365, Int.negSucc 77, Int.negSucc 114, Int.negSucc 4,
    Int.negSucc 3, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 734309539867, Int.ofNat 1455845791199, Int.negSucc 1352145362826, Int.ofNat 1050518941761, Int.negSucc 562437189899, Int.ofNat 57179324848, Int.ofNat 265892778117, Int.negSucc 332714359848,
    Int.ofNat 225108777487, Int.negSucc 83403293574, Int.negSucc 3093688338, Int.ofNat 25994575179, Int.negSucc 18012969022, Int.ofNat 7066269475, Int.negSucc 1776713481, Int.ofNat 308248200,
    Int.ofNat 2419660, Int.negSucc 37429924, Int.ofNat 20053154, Int.negSucc 12972384, Int.ofNat 3494593, Int.ofNat 9807670, Int.negSucc 31854251, Int.ofNat 21512667,
    Int.negSucc 20981262, Int.ofNat 13069388, Int.ofNat 12566224, Int.negSucc 20755409, Int.ofNat 26223480, Int.negSucc 11441014, Int.negSucc 5447890, Int.ofNat 11938991,
    Int.negSucc 26326678, Int.ofNat 13957004, Int.ofNat 17572004, Int.negSucc 24675945, Int.ofNat 7803121, Int.ofNat 16044162, Int.negSucc 18559601, Int.negSucc 5033320,
    Int.ofNat 14368580, Int.negSucc 122002, Int.negSucc 6959579, Int.ofNat 982811, Int.ofNat 2363991, Int.negSucc 560273, Int.negSucc 568209, Int.ofNat 163971,
    Int.ofNat 62983, Int.negSucc 3407, Int.ofNat 51204, Int.negSucc 6462, Int.negSucc 47345, Int.negSucc 12395, Int.ofNat 12350, Int.ofNat 6979,
    Int.ofNat 1877, Int.ofNat 1137, Int.negSucc 382, Int.negSucc 731, Int.negSucc 163, Int.negSucc 103, Int.negSucc 69, Int.ofNat 9,
    Int.negSucc 8, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 79614282425, Int.ofNat 205358438036, Int.negSucc 349127063242, Int.ofNat 569401910293, Int.negSucc 771111710155, Int.ofNat 824739741305, Int.negSucc 674842443554, Int.ofNat 396664951150,
    Int.negSucc 133132181440, Int.negSucc 18634284929, Int.ofNat 57852580137, Int.negSucc 40755014592, Int.ofNat 17216405248, Int.negSucc 4816482892, Int.ofNat 939742456, Int.negSucc 112464626,
    Int.ofNat 7906915, Int.negSucc 29749759, Int.ofNat 30797191, Int.negSucc 25397493, Int.ofNat 16321222, Int.negSucc 13933362, Int.negSucc 14514357, Int.ofNat 22002389,
    Int.negSucc 22392401, Int.ofNat 27594051, Int.negSucc 7175003, Int.negSucc 7867592, Int.ofNat 23807875, Int.negSucc 23880807, Int.ofNat 6629916, Int.ofNat 484075,
    Int.negSucc 19102214, Int.ofNat 27122134, Int.negSucc 1694570, Int.negSucc 20761212, Int.ofNat 20285016, Int.ofNat 1482040, Int.negSucc 20435472, Int.ofNat 7819242,
    Int.ofNat 11654928, Int.negSucc 6918962, Int.negSucc 4412521, Int.ofNat 3415103, Int.ofNat 1112719, Int.negSucc 1130690, Int.negSucc 170012, Int.ofNat 215965,
    Int.ofNat 5730, Int.ofNat 30804, Int.ofNat 28796, Int.negSucc 36890, Int.negSucc 33674, Int.ofNat 255, Int.ofNat 12811, Int.ofNat 5942,
    Int.ofNat 73, Int.ofNat 449, Int.negSucc 343, Int.negSucc 808, Int.negSucc 8, Int.negSucc 62, Int.negSucc 74, Int.ofNat 32,
    Int.negSucc 14, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 596232036254, Int.negSucc 1184616685553, Int.ofNat 1106029311662, Int.negSucc 856302048895, Int.ofNat 419413039553, Int.ofNat 75279299023, Int.negSucc 431155104087, Int.ofNat 532113270270,
    Int.negSucc 418404444860, Int.ofNat 228488022139, Int.negSucc 81075011292, Int.ofNat 11777834887, Int.ofNat 4985403446, Int.negSucc 3662950530, Int.ofNat 1147713293, Int.negSucc 229583700,
    Int.ofNat 16004592, Int.negSucc 4851181, Int.ofNat 21246884, Int.negSucc 31147696, Int.ofNat 21193659, Int.negSucc 27876476, Int.ofNat 11847712, Int.ofNat 9852490,
    Int.negSucc 14233061, Int.ofNat 29262474, Int.negSucc 23028910, Int.ofNat 10368704, Int.ofNat 9000855, Int.negSucc 26539638, Int.ofNat 16989888, Int.negSucc 10369803,
    Int.negSucc 3832475, Int.ofNat 26578632, Int.negSucc 19716818, Int.negSucc 5856393, Int.ofNat 23060443, Int.negSucc 14858646, Int.negSucc 12681940, Int.ofNat 17712573,
    Int.ofNat 3506329, Int.negSucc 10907219, Int.ofNat 168675, Int.ofNat 4545348, Int.negSucc 659457, Int.negSucc 1381542, Int.ofNat 339212, Int.ofNat 288662,
    Int.negSucc 104362, Int.ofNat 6670, Int.ofNat 47399, Int.negSucc 48195, Int.negSucc 40506, Int.ofNat 21017, Int.ofNat 16012, Int.negSucc 4110,
    Int.ofNat 1680, Int.ofNat 1332, Int.negSucc 2118, Int.ofNat 82, Int.ofNat 81, Int.negSucc 271, Int.ofNat 100, Int.negSucc 24,
    Int.negSucc 8, Int.ofNat 10, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 165177253554, Int.negSucc 353924165133, Int.ofNat 428870493192, Int.negSucc 543995352236, Int.ofNat 641895137995, Int.negSucc 642884773287, Int.ofNat 514139945037, Int.negSucc 306576381030,
    Int.ofNat 114698740337, Int.negSucc 2228936512, Int.negSucc 31198510355, Int.ofNat 24072153859, Int.negSucc 10493965817, Int.ofNat 3033363378, Int.negSucc 627412918, Int.ofNat 93107083,
    Int.negSucc 22321798, Int.ofNat 11892053, Int.negSucc 3988185, Int.negSucc 19303140, Int.ofNat 20697820, Int.negSucc 27320076, Int.ofNat 31079064, Int.negSucc 10490632,
    Int.ofNat 2059432, Int.ofNat 17573834, Int.negSucc 26686701, Int.ofNat 24101956, Int.negSucc 13955624, Int.negSucc 14171096, Int.ofNat 21402235, Int.negSucc 18687785,
    Int.ofNat 12886399, Int.ofNat 12732925, Int.negSucc 26431132, Int.ofNat 13932867, Int.ofNat 10673700, Int.negSucc 25084059, Int.ofNat 5618122, Int.ofNat 18570509,
    Int.negSucc 9546077, Int.negSucc 8482151, Int.ofNat 6416769, Int.ofNat 2454933, Int.negSucc 2863448, Int.negSucc 302146, Int.ofNat 918236, Int.negSucc 144393,
    Int.negSucc 179119, Int.ofNat 162531, Int.negSucc 2093, Int.negSucc 105005, Int.ofNat 10379, Int.ofNat 36255, Int.negSucc 5914, Int.negSucc 1223,
    Int.ofNat 4955, Int.negSucc 2656, Int.negSucc 957, Int.ofNat 666, Int.negSucc 451, Int.ofNat 2, Int.ofNat 76, Int.negSucc 59,
    Int.ofNat 21, Int.negSucc 3, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 114027509088, Int.negSucc 228353034900, Int.ofNat 215383029655, Int.negSucc 173456763899, Int.ofNat 121160422735, Int.negSucc 97543318221, Int.ofNat 114908470167, Int.negSucc 143331264862,
    Int.ofNat 145523253107, Int.negSucc 113741701979, Int.ofNat 68441264131, Int.negSucc 31871784249, Int.ofNat 11489446898, Int.negSucc 3159957254, Int.ofNat 608704232, Int.negSucc 62428343,
    Int.negSucc 23461325, Int.ofNat 26827712, Int.negSucc 25677314, Int.ofNat 7465862, Int.ofNat 6923790, Int.negSucc 13626706, Int.ofNat 32590221, Int.negSucc 25418534,
    Int.ofNat 20544719, Int.negSucc 5118528, Int.negSucc 14937236, Int.ofNat 22503351, Int.negSucc 29655934, Int.ofNat 10073428, Int.ofNat 10802314, Int.negSucc 17785447,
    Int.ofNat 24438770, Int.negSucc 8061876, Int.negSucc 16861076, Int.ofNat 23008079, Int.negSucc 9796453, Int.negSucc 15942875, Int.ofNat 20866001, Int.ofNat 4027259,
    Int.negSucc 15628712, Int.ofNat 1791797, Int.ofNat 7155678, Int.negSucc 2340917, Int.negSucc 2088412, Int.ofNat 1275247, Int.ofNat 228613, Int.negSucc 443725,
    Int.ofNat 181464, Int.ofNat 111560, Int.negSucc 150881, Int.negSucc 27389, Int.ofNat 52137, Int.ofNat 492, Int.negSucc 4689, Int.ofNat 6523,
    Int.negSucc 1529, Int.negSucc 1992, Int.ofNat 619, Int.negSucc 273, Int.negSucc 163, Int.ofNat 105, Int.negSucc 41, Int.ofNat 0,
    Int.ofNat 7, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 549418302697, Int.ofNat 1075263609613, Int.negSucc 946028959776, Int.ofNat 624813579488, Int.negSucc 151324145119, Int.negSucc 286839778747, Int.ofNat 500084134117, Int.negSucc 450335735670,
    Int.ofNat 257208284049, Int.negSucc 75425778726, Int.negSucc 17583370327, Int.ofNat 34302733266, Int.negSucc 20757565481, Int.ofNat 7599473485, Int.negSucc 1858705395, Int.ofNat 320976797,
    Int.negSucc 46730501, Int.ofNat 22601696, Int.negSucc 33781219, Int.ofNat 31015250, Int.negSucc 12377266, Int.ofNat 9726314, Int.ofNat 14002460, Int.negSucc 24078419,
    Int.ofNat 26425773, Int.negSucc 25139079, Int.ofNat 5536902, Int.ofNat 6642982, Int.negSucc 25240116, Int.ofNat 26835543, Int.negSucc 7473869, Int.negSucc 4326398,
    Int.ofNat 21107930, Int.negSucc 23909899, Int.ofNat 1415937, Int.ofNat 17746876, Int.negSucc 20628324, Int.ofNat 1572920, Int.ofNat 19555937, Int.negSucc 10248205,
    Int.negSucc 9790553, Int.ofNat 8271181, Int.ofNat 2702004, Int.negSucc 3883913, Int.negSucc 90770, Int.ofNat 1148891, Int.negSucc 303716, Int.negSucc 126811,
    Int.ofNat 197639, Int.negSucc 62701, Int.negSucc 93527, Int.ofNat 25309, Int.ofNat 27351, Int.negSucc 1247, Int.negSucc 1007, Int.ofNat 2133,
    Int.negSucc 1097, Int.negSucc 1300, Int.ofNat 374, Int.negSucc 115, Int.negSucc 146, Int.ofNat 101, Int.negSucc 39, Int.ofNat 2,
    Int.ofNat 6, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc5_p4 : List (List Int) := [
  [
    Int.negSucc 251675915403, Int.ofNat 539260449652, Int.negSucc 639770752570, Int.ofNat 762676760136, Int.negSucc 817108927601, Int.ofNat 718122060805, Int.negSucc 470747295780, Int.ofNat 181648209553,
    Int.ofNat 25614714975, Int.negSucc 102818182100, Int.ofNat 87845358596, Int.negSucc 46036140815, Int.ofNat 16317214687, Int.negSucc 3962776129, Int.ofNat 663342316, Int.negSucc 64593691,
    Int.negSucc 5049668, Int.ofNat 7268477, Int.negSucc 16049317, Int.ofNat 36247404, Int.negSucc 25937014, Int.ofNat 26411091, Int.negSucc 13948430, Int.negSucc 7307205,
    Int.ofNat 17131659, Int.negSucc 30520075, Int.ofNat 22622854, Int.negSucc 12563518, Int.negSucc 5879895, Int.ofNat 27204539, Int.negSucc 21299046, Int.ofNat 11487979,
    Int.ofNat 4893189, Int.negSucc 25350236, Int.ofNat 20301317, Int.ofNat 2035492, Int.negSucc 21713959, Int.ofNat 18285533, Int.ofNat 9255834, Int.negSucc 19150740,
    Int.negSucc 21748, Int.ofNat 10914983, Int.negSucc 2420636, Int.negSucc 4126546, Int.ofNat 1702651, Int.ofNat 1014856, Int.negSucc 725373, Int.negSucc 61221,
    Int.ofNat 259588, Int.negSucc 99947, Int.negSucc 108401, Int.ofNat 62379, Int.ofNat 36689, Int.negSucc 24067, Int.ofNat 627, Int.ofNat 8244,
    Int.negSucc 5760, Int.negSucc 489, Int.ofNat 1667, Int.negSucc 1063, Int.ofNat 164, Int.ofNat 165, Int.negSucc 157, Int.ofNat 70,
    Int.negSucc 14, Int.negSucc 4, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 455661812919, Int.negSucc 898803395615, Int.ofNat 804252670565, Int.negSucc 530283833042, Int.ofNat 80070447474, Int.ofNat 389996278034, Int.negSucc 673914520732, Int.ofNat 677201855940,
    Int.negSucc 477309994114, Int.ofNat 236653271080, Int.negSucc 72412296937, Int.ofNat 3851843769, Int.ofNat 8619549955, Int.negSucc 4787186218, Int.ofNat 1419201710, Int.negSucc 296782701,
    Int.ofNat 54008538, Int.negSucc 10152482, Int.ofNat 13069339, Int.ofNat 12571156, Int.negSucc 24549718, Int.ofNat 28530559, Int.negSucc 34351716, Int.ofNat 18718870,
    Int.negSucc 6364961, Int.negSucc 16417741, Int.ofNat 26974502, Int.negSucc 26373312, Int.ofNat 20389625, Int.ofNat 7724958, Int.negSucc 22497469, Int.ofNat 22779705,
    Int.negSucc 16407372, Int.negSucc 7900875, Int.ofNat 25287408, Int.negSucc 20337688, Int.negSucc 3321771, Int.ofNat 26347605, Int.negSucc 13992957, Int.negSucc 15496761,
    Int.ofNat 15091182, Int.ofNat 4667466, Int.negSucc 8875541, Int.ofNat 141664, Int.ofNat 3528196, Int.negSucc 1013926, Int.negSucc 914003, Int.ofNat 713113,
    Int.ofNat 71354, Int.negSucc 352998, Int.ofNat 70746, Int.ofNat 118084, Int.negSucc 53452, Int.negSucc 11726, Int.ofNat 24176, Int.negSucc 9324,
    Int.negSucc 3911, Int.ofNat 4369, Int.negSucc 1673, Int.negSucc 255, Int.ofNat 572, Int.negSucc 308, Int.ofNat 70, Int.ofNat 18,
    Int.negSucc 26, Int.ofNat 14, Int.negSucc 4, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 113500700573, Int.negSucc 256669809099, Int.ofNat 355077731833, Int.negSucc 511742049109, Int.ofNat 647055328048, Int.negSucc 651393871927, Int.ofNat 487826050648, Int.negSucc 236490141641,
    Int.ofNat 25019060769, Int.ofNat 74823760627, Int.negSucc 79571147106, Int.ofNat 46828164981, Int.negSucc 18512313179, Int.ofNat 5098784130, Int.negSucc 964785633, Int.ofNat 95011992,
    Int.ofNat 36352920, Int.negSucc 30812427, Int.ofNat 32201010, Int.negSucc 24651589, Int.ofNat 2876184, Int.ofNat 7727735, Int.negSucc 28420418, Int.ofNat 31151791,
    Int.negSucc 30360134, Int.ofNat 15412413, Int.ofNat 8198861, Int.negSucc 19341988, Int.ofNat 32644468, Int.negSucc 21697736, Int.negSucc 2228770, Int.ofNat 15967644,
    Int.negSucc 26467441, Int.ofNat 16561357, Int.ofNat 6722025, Int.negSucc 21988545, Int.ofNat 21075824, Int.ofNat 4828632, Int.negSucc 25370187, Int.ofNat 8277286,
    Int.ofNat 14516068, Int.negSucc 9682923, Int.negSucc 4431004, Int.ofNat 5757642, Int.negSucc 17452, Int.negSucc 2237422, Int.ofNat 899520, Int.ofNat 543625,
    Int.negSucc 620326, Int.negSucc 25231, Int.ofNat 244428, Int.negSucc 63391, Int.negSucc 47336, Int.ofNat 43658, Int.negSucc 5811, Int.negSucc 12310,
    Int.ofNat 7284, Int.negSucc 685, Int.negSucc 1802, Int.ofNat 1227, Int.negSucc 289, Int.negSucc 125, Int.ofNat 151, Int.negSucc 73,
    Int.ofNat 17, Int.ofNat 2, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 56557576563, Int.negSucc 105285266407, Int.ofNat 77965442334, Int.negSucc 36501907379, Int.ofNat 12307612798, Int.negSucc 37606150091, Int.ofNat 103775123586, Int.negSucc 162302264941,
    Int.ofNat 171479304824, Int.negSucc 132155216132, Int.ofNat 76531346278, Int.negSucc 33510627156, Int.ofNat 11037085364, Int.negSucc 2680510240, Int.ofNat 458109651, Int.negSucc 42334120,
    Int.ofNat 10347689, Int.negSucc 20506307, Int.ofNat 26090724, Int.negSucc 38492172, Int.ofNat 28461031, Int.negSucc 23725424, Int.ofNat 3366375, Int.ofNat 14233103,
    Int.negSucc 25949732, Int.ofNat 34719133, Int.negSucc 19034882, Int.ofNat 5528502, Int.ofNat 15398804, Int.negSucc 30796624, Int.ofNat 19737216, Int.negSucc 5485590,
    Int.negSucc 13770068, Int.ofNat 24981768, Int.negSucc 12684327, Int.negSucc 4729515, Int.ofNat 18674850, Int.negSucc 16087823, Int.negSucc 7417988, Int.ofNat 17575199,
    Int.negSucc 2210119, Int.negSucc 9262294, Int.ofNat 4307240, Int.ofNat 2470013, Int.negSucc 2676035, Int.ofNat 238136, Int.ofNat 1000670, Int.negSucc 593466,
    Int.negSucc 210907, Int.ofNat 298566, Int.negSucc 22506, Int.negSucc 74099, Int.ofNat 42849, Int.ofNat 2714, Int.negSucc 15469, Int.ofNat 5665,
    Int.ofNat 924, Int.negSucc 2154, Int.ofNat 882, Int.ofNat 28, Int.negSucc 228, Int.ofNat 129, Int.negSucc 29, Int.negSucc 8,
    Int.ofNat 11, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 152564858539, Int.ofNat 291171380117, Int.negSucc 231062262449, Int.ofNat 103461849890, Int.ofNat 62840430231, Int.negSucc 191576113692, Int.ofNat 222002134351, Int.negSucc 160565795465,
    Int.ofNat 67341505537, Int.ofNat 111186661, Int.negSucc 24158046867, Int.ofNat 20386033036, Int.negSucc 9987481865, Int.ofNat 3287304168, Int.negSucc 767728222, Int.ofNat 143679092,
    Int.negSucc 34921894, Int.ofNat 9383020, Int.negSucc 4652989, Int.negSucc 18856940, Int.ofNat 26358568, Int.negSucc 32343682, Int.ofNat 31589691, Int.negSucc 13616185,
    Int.ofNat 857673, Int.ofNat 22755968, Int.negSucc 29598621, Int.ofNat 24662667, Int.negSucc 13107616, Int.negSucc 14704082, Int.ofNat 25298297, Int.negSucc 21175596,
    Int.ofNat 7730653, Int.ofNat 16389391, Int.negSucc 22593906, Int.ofNat 8699286, Int.ofNat 8597638, Int.negSucc 17609985, Int.ofNat 5917397, Int.ofNat 10837499,
    Int.negSucc 8402915, Int.negSucc 2936868, Int.ofNat 4667492, Int.negSucc 348857, Int.negSucc 1348322, Int.ofNat 690944, Int.ofNat 55730, Int.negSucc 329131,
    Int.ofNat 108184, Int.ofNat 75894, Int.negSucc 37721, Int.ofNat 715, Int.ofNat 6315, Int.negSucc 2948, Int.negSucc 1344, Int.ofNat 94,
    Int.ofNat 407, Int.negSucc 336, Int.ofNat 10, Int.ofNat 112, Int.negSucc 82, Int.ofNat 26, Int.ofNat 1, Int.negSucc 7,
    Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 386262623879, Int.ofNat 775397370022, Int.negSucc 745458548326, Int.ofNat 611105225937, Int.negSucc 354415494987, Int.ofNat 51337958678, Int.ofNat 177921225878, Int.negSucc 259904493891,
    Int.ofNat 213855636780, Int.negSucc 117778667280, Int.ofNat 40374417400, Int.negSucc 3958811645, Int.negSucc 4151409228, Int.ofNat 2628208091, Int.negSucc 829220526, Int.ofNat 188686265,
    Int.negSucc 56544875, Int.ofNat 28174112, Int.negSucc 31747333, Int.ofNat 19140582, Int.ofNat 2342789, Int.negSucc 12750451, Int.ofNat 32824078, Int.negSucc 32665445,
    Int.ofNat 28246083, Int.negSucc 10439081, Int.negSucc 14809901, Int.ofNat 26203030, Int.negSucc 34190757, Int.ofNat 17408795, Int.ofNat 10199691, Int.negSucc 24472866,
    Int.ofNat 28187149, Int.negSucc 8856550, Int.negSucc 19432775, Int.ofNat 26269225, Int.negSucc 8194703, Int.negSucc 16956825, Int.ofNat 19049617, Int.ofNat 3154548,
    Int.negSucc 13854882, Int.ofNat 2710692, Int.ofNat 6010739, Int.negSucc 2684256, Int.negSucc 1587554, Int.ofNat 1366974, Int.ofNat 114488, Int.negSucc 545443,
    Int.ofNat 126258, Int.ofNat 184771, Int.negSucc 91736, Int.negSucc 36133, Int.ofNat 45659, Int.negSucc 8044, Int.negSucc 13183, Int.ofNat 9100,
    Int.negSucc 809, Int.negSucc 2385, Int.ofNat 1679, Int.negSucc 388, Int.negSucc 193, Int.ofNat 226, Int.negSucc 108, Int.ofNat 24,
    Int.ofNat 5, Int.negSucc 8, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 228467650853, Int.negSucc 419860120791, Int.ofNat 262591950320, Int.ofNat 66194512178, Int.negSucc 484017405425, Int.ofNat 783878770671, Int.negSucc 804642866340, Int.ofNat 572203425872,
    Int.negSucc 261172714897, Int.ofNat 37035740850, Int.ofNat 50987345368, Int.negSucc 50501278484, Int.ofNat 25648892211, Int.negSucc 8492290260, Int.ofNat 1927418941, Int.negSucc 298309082,
    Int.ofNat 6569751, Int.ofNat 25438138, Int.negSucc 28278446, Int.ofNat 43605959, Int.negSucc 32312733, Int.ofNat 23873602, Int.negSucc 2928903, Int.negSucc 19131139,
    Int.ofNat 32880340, Int.negSucc 40764223, Int.ofNat 23822935, Int.negSucc 3413874, Int.negSucc 22500486, Int.ofNat 40385277, Int.negSucc 27368976, Int.ofNat 2626088,
    Int.ofNat 24091143, Int.negSucc 36439336, Int.ofNat 16740648, Int.ofNat 17837932, Int.negSucc 34524587, Int.ofNat 11996599, Int.ofNat 22943218, Int.negSucc 21319734,
    Int.negSucc 6614655, Int.ofNat 14954364, Int.negSucc 1363861, Int.negSucc 6554312, Int.ofNat 2618283, Int.ofNat 1803404, Int.negSucc 1667740, Int.negSucc 147267,
    Int.ofNat 705332, Int.negSucc 172723, Int.negSucc 188849, Int.ofNat 130956, Int.ofNat 9244, Int.negSucc 48625, Int.ofNat 19109, Int.ofNat 5610,
    Int.negSucc 8691, Int.ofNat 3094, Int.ofNat 657, Int.negSucc 1208, Int.ofNat 567, Int.negSucc 62, Int.negSucc 90, Int.ofNat 72,
    Int.negSucc 29, Int.ofNat 5, Int.ofNat 1, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 416238200723, Int.negSucc 851222324904, Int.ofNat 871129227666, Int.negSucc 807046508685, Int.ofNat 591760995323, Int.negSucc 249372378688, Int.negSucc 96670530185, Int.ofNat 308033091788,
    Int.negSucc 335243376421, Int.ofNat 239097503322, Int.negSucc 120527506623, Int.ofNat 41943877709, Int.negSucc 8931753976, Int.ofNat 603099313, Int.ofNat 278259558, Int.negSucc 143418046,
    Int.ofNat 56117430, Int.negSucc 14778091, Int.ofNat 11125535, Int.ofNat 12268020, Int.negSucc 30839681, Int.ofNat 38786340, Int.negSucc 42548500, Int.ofNat 27346918,
    Int.negSucc 8626772, Int.negSucc 20558065, Int.ofNat 38152352, Int.negSucc 39143900, Int.ofNat 26789295, Int.ofNat 7546605, Int.negSucc 34444254, Int.ofNat 38707718,
    Int.negSucc 20876279, Int.negSucc 14413605, Int.ofNat 39054484, Int.negSucc 30160145, Int.negSucc 9687935, Int.ofNat 39272762, Int.negSucc 17671134, Int.negSucc 21618689,
    Int.ofNat 21712988, Int.ofNat 4488200, Int.negSucc 13201874, Int.ofNat 2483505, Int.ofNat 5060672, Int.negSucc 2904986, Int.negSucc 1060147, Int.ofNat 1549615,
    Int.negSucc 134976, Int.negSucc 513451, Int.ofNat 243083, Int.ofNat 76945, Int.negSucc 115142, Int.ofNat 25746, Int.ofNat 24131, Int.negSucc 20011,
    Int.ofNat 3298, Int.ofNat 3966, Int.negSucc 3221, Int.ofNat 884, Int.ofNat 272, Int.negSucc 392, Int.ofNat 198, Int.negSucc 48,
    Int.negSucc 7, Int.ofNat 14, Int.negSucc 8, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc5_p5 : List (List Int) := [
  [
    Int.negSucc 205696109801, Int.ofNat 378733195661, Int.negSucc 233905004002, Int.negSucc 80688379157, Int.ofNat 495734143139, Int.negSucc 812976342794, Int.ofNat 862861928059, Int.negSucc 650692079179,
    Int.ofNat 337269411700, Int.negSucc 92201764926, Int.negSucc 20706260307, Int.ofNat 37963075787, Int.negSucc 21792545181, Int.ofNat 7619870664, Int.negSucc 1774203705, Int.ofNat 264566374,
    Int.ofNat 17632980, Int.negSucc 40832793, Int.ofNat 38866896, Int.negSucc 39771277, Int.ofNat 20872691, Int.negSucc 3378429, Int.negSucc 20911117, Int.ofNat 36102398,
    Int.negSucc 43200644, Int.ofNat 34206128, Int.negSucc 7685199, Int.negSucc 16754177, Int.ofNat 39834726, Int.negSucc 41525393, Int.ofNat 16563742, Int.ofNat 15304409,
    Int.negSucc 38877744, Int.ofNat 35178337, Int.negSucc 4343838, Int.negSucc 31967271, Int.ofNat 40071278, Int.negSucc 1831276, Int.negSucc 35775187, Int.ofNat 21079120,
    Int.ofNat 14832549, Int.negSucc 18888432, Int.negSucc 633479, Int.ofNat 9584233, Int.negSucc 3349798, Int.negSucc 2961623, Int.ofNat 2497059, Int.ofNat 273567,
    Int.negSucc 1031588, Int.ofNat 289417, Int.ofNat 242341, Int.negSucc 195643, Int.ofNat 2641, Int.ofNat 60132, Int.negSucc 28432, Int.negSucc 4215,
    Int.ofNat 10339, Int.negSucc 4294, Int.negSucc 422, Int.ofNat 1363, Int.negSucc 709, Int.ofNat 110, Int.ofNat 92, Int.negSucc 83,
    Int.ofNat 36, Int.negSucc 7, Int.negSucc 1, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 333275955867, Int.ofNat 687339113291, Int.negSucc 723765382713, Int.ofNat 707360144157, Int.negSucc 567915595632, Int.ofNat 300509813787, Int.ofNat 4599572904, Int.negSucc 219775864298,
    Int.ofNat 278784983519, Int.negSucc 216294250384, Int.ofNat 117686830017, Int.negSucc 45237466690, Int.ofNat 11656551651, Int.negSucc 1717832352, Int.ofNat 16393412, Int.ofNat 85191189,
    Int.negSucc 36050069, Int.ofNat 94654, Int.ofNat 7194172, Int.negSucc 26646056, Int.ofNat 37557777, Int.negSucc 39894085, Int.ofNat 31918416, Int.negSucc 13675380,
    Int.negSucc 7903817, Int.ofNat 32090748, Int.negSucc 39135439, Int.ofNat 32681170, Int.negSucc 11611490, Int.negSucc 20173628, Int.ofNat 38116395, Int.negSucc 34032547,
    Int.ofNat 8170413, Int.ofNat 23912564, Int.negSucc 38111290, Int.ofNat 22465648, Int.ofNat 17774975, Int.negSucc 39956187, Int.ofNat 11426247, Int.ofNat 25339146,
    Int.negSucc 20153442, Int.negSucc 6505363, Int.ofNat 13739561, Int.negSucc 2306393, Int.negSucc 5574692, Int.ofNat 3181418, Int.ofNat 1134514, Int.negSucc 1670444,
    Int.ofNat 210738, Int.ofNat 513937, Int.negSucc 277837, Int.negSucc 58668, Int.ofNat 114519, Int.negSucc 32284, Int.negSucc 20318, Int.ofNat 19688,
    Int.negSucc 4210, Int.negSucc 3337, Int.ofNat 3081, Int.negSucc 956, Int.negSucc 194, Int.ofNat 359, Int.negSucc 193, Int.ofNat 51,
    Int.ofNat 4, Int.negSucc 13, Int.ofNat 8, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 148149446679, Int.negSucc 274344026903, Int.ofNat 172873866465, Int.ofNat 54867425286, Int.negSucc 364492291754, Int.ofNat 612689382643, Int.negSucc 668105807351, Int.ofNat 523186672699,
    Int.negSucc 290073315143, Int.ofNat 97301039266, Int.negSucc 372583122, Int.negSucc 21751685581, Int.ofNat 14246366269, Int.negSucc 5234239234, Int.ofNat 1247300284, Int.negSucc 181822739,
    Int.negSucc 22065088, Int.ofNat 35374886, Int.negSucc 30503342, Int.ofNat 24496695, Int.negSucc 8261690, Int.negSucc 8640080, Int.ofNat 25596870, Int.negSucc 33099268,
    Int.ofNat 34041534, Int.negSucc 19706176, Int.negSucc 2747128, Int.ofNat 21914741, Int.negSucc 35437846, Int.ofNat 29103696, Int.negSucc 6175161, Int.negSucc 19889500,
    Int.ofNat 33994641, Int.negSucc 23729315, Int.negSucc 2828214, Int.ofNat 29304051, Int.negSucc 30825902, Int.negSucc 3376229, Int.ofNat 31074479, Int.negSucc 15227133,
    Int.negSucc 13771907, Int.ofNat 15584026, Int.ofNat 833946, Int.negSucc 8292567, Int.ofNat 2935923, Int.ofNat 2533225, Int.negSucc 2167808, Int.negSucc 162298,
    Int.ofNat 859262, Int.negSucc 275281, Int.negSucc 184039, Int.ofNat 163549, Int.negSucc 9588, Int.negSucc 46389, Int.ofNat 23821, Int.ofNat 2352,
    Int.negSucc 7998, Int.ofNat 3527, Int.ofNat 227, Int.negSucc 1050, Int.ofNat 565, Int.negSucc 94, Int.negSucc 70, Int.ofNat 66,
    Int.negSucc 28, Int.ofNat 6, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 240264608518, Int.negSucc 496790077434, Int.ofNat 527671138858, Int.negSucc 524208886319, Int.ofNat 432898104988, Int.negSucc 244846007718, Int.ofNat 21838682026, Int.ofNat 142269259608,
    Int.negSucc 194501326227, Int.ofNat 155669800430, Int.negSucc 86645186274, Int.ofNat 34106481517, Int.negSucc 9099390633, Int.ofNat 1452903541, Int.negSucc 60461487, Int.negSucc 50789708,
    Int.ofNat 18649776, Int.ofNat 6334287, Int.negSucc 12467190, Int.ofNat 23510037, Int.negSucc 28729732, Int.ofNat 27431707, Int.negSucc 17551233, Int.ofNat 3981892,
    Int.ofNat 12207687, Int.negSucc 26418998, Int.ofNat 27515315, Int.negSucc 19835714, Int.ofNat 1985198, Int.ofNat 18696605, Int.negSucc 28081837, Int.ofNat 21741008,
    Int.negSucc 655003, Int.negSucc 20146754, Int.ofNat 26276268, Int.negSucc 12898832, Int.negSucc 15434238, Int.ofNat 28216322, Int.negSucc 5927593, Int.negSucc 18863178,
    Int.ofNat 13859901, Int.ofNat 4968164, Int.negSucc 9977324, Int.ofNat 1694887, Int.ofNat 4066077, Int.negSucc 2337727, Int.negSucc 774778, Int.ofNat 1205978,
    Int.negSucc 177822, Int.negSucc 360146, Int.ofNat 202346, Int.ofNat 37378, Int.negSucc 81099, Int.ofNat 23726, Int.ofNat 14193, Int.negSucc 14123,
    Int.ofNat 3064, Int.ofNat 2422, Int.negSucc 2254, Int.ofNat 699, Int.ofNat 148, Int.negSucc 271, Int.ofNat 146, Int.negSucc 39,
    Int.negSucc 3, Int.ofNat 10, Int.negSucc 6, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 113196398842, Int.ofNat 212644334610, Int.negSucc 145059753429, Int.negSucc 13003529030, Int.ofNat 234829599387, Int.negSucc 420933736726, Int.ofNat 474602996193, Int.negSucc 383353371462,
    Int.ofNat 221868851272, Int.negSucc 82104189573, Int.ofNat 7787730479, Int.ofNat 12306499811, Int.negSucc 9191558024, Int.ofNat 3531149852, Int.negSucc 862266595, Int.ofNat 127743785,
    Int.ofNat 13862406, Int.negSucc 22614977, Int.ofNat 17398845, Int.negSucc 11713766, Int.ofNat 1589707, Int.ofNat 9890171, Int.negSucc 18620613, Int.ofNat 21513417,
    Int.negSucc 20004891, Int.ofNat 8787532, Int.ofNat 5133129, Int.negSucc 16518985, Int.ofNat 22449849, Int.negSucc 15944993, Int.ofNat 999243, Int.ofNat 14985447,
    Int.negSucc 21449593, Int.ofNat 12588608, Int.ofNat 3961977, Int.negSucc 19077672, Int.ofNat 18222605, Int.ofNat 3775340, Int.negSucc 19593808, Int.ofNat 8755294,
    Int.ofNat 8873890, Int.negSucc 9709064, Int.negSucc 592547, Int.ofNat 5244508, Int.negSucc 1825075, Int.negSucc 1582622, Int.ofNat 1349819, Int.ofNat 100462,
    Int.negSucc 535370, Int.ofNat 166993, Int.ofNat 117301, Int.negSucc 101352, Int.ofNat 3869, Int.ofNat 30082, Int.negSucc 14666, Int.negSucc 2090,
    Int.ofNat 5333, Int.negSucc 2201, Int.negSucc 262, Int.ofNat 740, Int.negSucc 377, Int.ofNat 51, Int.ofNat 56, Int.negSucc 48,
    Int.ofNat 20, Int.negSucc 4, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 152276447051, Int.ofNat 317318216551, Int.negSucc 345632066952, Int.ofNat 358725077985, Int.negSucc 316537560515, Int.ofNat 203372533334, Int.negSucc 53457212638, Int.negSucc 68565410522,
    Int.ofNat 118689918134, Int.negSucc 103180996869, Int.ofNat 60819223446, Int.negSucc 25373759116, Int.ofNat 7339726634, Int.negSucc 1377851686, Int.ofNat 133306353, Int.ofNat 16842463,
    Int.negSucc 8201729, Int.negSucc 6193582, Int.ofNat 9698368, Int.negSucc 14339011, Int.ofNat 16707410, Int.negSucc 14637906, Int.ofNat 7764761, Int.negSucc 124068,
    Int.negSucc 9080275, Int.ofNat 15763970, Int.negSucc 15067383, Int.ofNat 9631974, Int.ofNat 1073698, Int.negSucc 11737251, Int.ofNat 15838405, Int.negSucc 11092527,
    Int.negSucc 1451476, Int.ofNat 12073940, Int.negSucc 14161404, Int.ofNat 6155848, Int.ofNat 9451450, Int.negSucc 15463708, Int.ofNat 2562004, Int.ofNat 10635388,
    Int.negSucc 7535173, Int.negSucc 2920052, Int.ofNat 5585760, Int.negSucc 846126, Int.negSucc 2306662, Int.ofNat 1265664, Int.ofNat 473867, Int.negSucc 675136,
    Int.ofNat 73369, Int.ofNat 216352, Int.negSucc 109028, Int.negSucc 30773, Int.ofNat 49472, Int.negSucc 11569, Int.negSucc 10686, Int.ofNat 9009,
    Int.negSucc 1433, Int.negSucc 1934, Int.ofNat 1570, Int.negSucc 429, Int.negSucc 147, Int.ofNat 209, Int.negSucc 107, Int.ofNat 27,
    Int.ofNat 3, Int.negSucc 8, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 93037964717, Int.negSucc 179240553181, Int.ofNat 139182052029, Int.negSucc 35859840077, Int.negSucc 119372084317, Int.ofNat 261768433677, Int.negSucc 320250942286, Int.ofNat 275957494455,
    Int.negSucc 172629663942, Int.ofNat 73891499236, Int.negSucc 15761479369, Int.negSucc 4023155652, Int.ofNat 4988742885, Int.negSucc 2159906388, Int.ofNat 561631592, Int.negSucc 89804514,
    Int.negSucc 4873266, Int.ofNat 11995744, Int.negSucc 7830146, Int.ofNat 4634777, Int.ofNat 352156, Int.negSucc 6557972, Int.ofNat 10187591, Int.negSucc 11026286,
    Int.ofNat 9572609, Int.negSucc 3269884, Int.negSucc 3716898, Int.ofNat 9158857, Int.negSucc 11266333, Int.ofNat 7275551, Int.ofNat 371695, Int.negSucc 8315583,
    Int.ofNat 10716416, Int.negSucc 5525552, Int.negSucc 2542073, Int.ofNat 9728330, Int.negSucc 8761332, Int.negSucc 2410574, Int.ofNat 9770334, Int.negSucc 4092775,
    Int.negSucc 4596810, Int.ofNat 4785825, Int.ofNat 483813, Int.negSucc 2652965, Int.ofNat 805005, Int.ofNat 864908, Int.negSucc 651709, Int.negSucc 106922,
    Int.ofNat 285158, Int.negSucc 65008, Int.negSucc 77450, Int.ofNat 53149, Int.ofNat 4601, Int.negSucc 19971, Int.ofNat 7874, Int.ofNat 2492,
    Int.negSucc 3789, Int.ofNat 1372, Int.ofNat 293, Int.negSucc 559, Int.ofNat 274, Int.negSucc 37, Int.negSucc 40, Int.ofNat 35,
    Int.negSucc 15, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 78080094153, Int.negSucc 166067264849, Int.ofNat 193417397740, Int.negSucc 224239447808, Int.ofNat 229344371037, Int.negSucc 184401609700, Int.ofNat 97309146593, Int.negSucc 7482410538,
    Int.negSucc 46425867627, Int.ofNat 55483970739, Int.negSucc 38360922935, Int.ofNat 18223883343, Int.negSucc 6095673677, Int.ofNat 1415770759, Int.negSucc 218891842, Int.ofNat 13343291,
    Int.ofNat 2443306, Int.ofNat 3849410, Int.negSucc 5549577, Int.ofNat 6885310, Int.negSucc 7948722, Int.ofNat 6539949, Int.negSucc 2886211, Int.negSucc 628869,
    Int.ofNat 4855389, Int.negSucc 7593664, Int.ofNat 6844056, Int.negSucc 3983387, Int.negSucc 1124541, Int.ofNat 5714480, Int.negSucc 7319282, Int.ofNat 4811079,
    Int.ofNat 1210482, Int.negSucc 5637603, Int.ofNat 6279239, Int.negSucc 2566095, Int.negSucc 4507052, Int.ofNat 6890221, Int.negSucc 916317, Int.negSucc 4913553,
    Int.ofNat 3271664, Int.ofNat 1557285, Int.negSucc 2528149, Int.ofNat 194101, Int.ofNat 1147542, Int.negSucc 506175, Int.negSucc 316250, Int.ofNat 321222,
    Int.ofNat 12147, Int.negSucc 130576, Int.ofNat 45968, Int.ofNat 30541, Int.negSucc 30681, Int.ofNat 3475, Int.ofNat 9144, Int.negSucc 6185,
    Int.ofNat 526, Int.ofNat 1657, Int.negSucc 1208, Int.ofNat 309, Int.ofNat 125, Int.negSucc 167, Int.ofNat 87, Int.negSucc 23,
    Int.negSucc 2, Int.ofNat 6, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc5_p6 : List (List Int) := [
  [
    Int.negSucc 71761815207, Int.ofNat 142410112195, Int.negSucc 126137907326, Int.ofNat 71727085185, Int.ofNat 22461992583, Int.negSucc 123078796873, Int.ofNat 183097940300, Int.negSucc 179014448347,
    Int.ofNat 127202216304, Int.negSucc 65514053079, Int.ofNat 22419531390, Int.negSucc 3275857045, Int.negSucc 1213677267, Int.ofNat 911303540, Int.negSucc 283670807, Int.ofNat 52625968,
    Int.ofNat 157851, Int.negSucc 5629663, Int.ofNat 2877774, Int.negSucc 1445603, Int.negSucc 485763, Int.ofNat 3347709, Int.negSucc 4663016, Int.ofNat 4717058,
    Int.negSucc 3952215, Int.ofNat 1054561, Int.ofNat 1937373, Int.negSucc 4154858, Int.ofNat 4784150, Int.negSucc 2914557, Int.negSucc 305216, Int.ofNat 3748674,
    Int.negSucc 4467910, Int.ofNat 2125649, Int.ofNat 1089386, Int.negSucc 4054584, Int.ofNat 3538993, Int.ofNat 1105371, Int.negSucc 4024371, Int.ofNat 1517848,
    Int.ofNat 2076998, Int.negSucc 1876658, Int.negSucc 442412, Int.ofNat 1158443, Int.negSucc 190960, Int.negSucc 482656, Int.ofNat 252678, Int.ofNat 123234,
    Int.negSucc 153363, Int.ofNat 8212, Int.ofNat 59032, Int.negSucc 29612, Int.negSucc 8505, Int.ofNat 15313, Int.negSucc 5240, Int.negSucc 2244,
    Int.ofNat 3031, Int.negSucc 1168, Int.negSucc 148, Int.ofNat 418, Int.negSucc 237, Int.ofNat 56, Int.ofNat 16, Int.negSucc 23,
    Int.ofNat 12, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 26888093508, Int.ofNat 59945512221, Int.negSucc 81079926513, Int.ofNat 115984691907, Int.negSucc 147661189862, Int.ofNat 151148567229, Int.negSucc 116663189081, Int.ofNat 60734218054,
    Int.negSucc 11798329324, Int.negSucc 13007462881, Int.ofNat 16144609894, Int.negSucc 9972297456, Int.ofNat 4057653784, Int.negSucc 1141008928, Int.ofNat 223128934, Int.negSucc 27009559,
    Int.ofNat 566827, Int.negSucc 1815305, Int.ofNat 2773272, Int.negSucc 2848311, Int.ofNat 3202692, Int.negSucc 2591903, Int.ofNat 858865, Int.ofNat 524384,
    Int.negSucc 2181003, Int.ofNat 3197500, Int.negSucc 2756236, Int.ofNat 1499278, Int.ofNat 631101, Int.negSucc 2315874, Int.ofNat 2988008, Int.negSucc 1909355,
    Int.negSucc 569126, Int.ofNat 2148724, Int.negSucc 2402866, Int.ofNat 1006001, Int.ofNat 1680314, Int.negSucc 2576914, Int.ofNat 268162, Int.ofNat 1932397,
    Int.negSucc 1088171, Int.negSucc 820097, Int.ofNat 949270, Int.ofNat 142618, Int.negSucc 565598, Int.ofNat 118656, Int.ofNat 244557, Int.negSucc 152268,
    Int.negSucc 52850, Int.ofNat 92403, Int.negSucc 20281, Int.negSucc 28457, Int.ofNat 22937, Int.negSucc 1696, Int.negSucc 7387, Int.ofNat 4971,
    Int.negSucc 600, Int.negSucc 1193, Int.ofNat 960, Int.negSucc 300, Int.negSucc 56, Int.ofNat 117, Int.negSucc 69, Int.ofNat 22,
    Int.negSucc 1, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 47934572897, Int.negSucc 97838841796, Int.ofNat 97160846086, Int.negSucc 79699828902, Int.ofNat 37487413464, Int.ofNat 19843080369, Int.negSucc 68218243152, Int.ofNat 86878589071,
    Int.negSucc 74189702251, Int.ofNat 46066235996, Int.negSucc 20699203078, Int.ofNat 6286492486, Int.negSucc 1008160485, Int.negSucc 60132295, Int.ofNat 75170588, Int.negSucc 20500736,
    Int.ofNat 886714, Int.ofNat 2362546, Int.negSucc 875751, Int.ofNat 158375, Int.ofNat 353512, Int.negSucc 1546623, Int.ofNat 1978537, Int.negSucc 1812901,
    Int.ofNat 1477860, Int.negSucc 276418, Int.negSucc 876409, Int.ofNat 1744767, Int.negSucc 1858211, Int.ofNat 1140363, Int.ofNat 68920, Int.negSucc 1475083,
    Int.ofNat 1674831, Int.negSucc 828522, Int.negSucc 296584, Int.ofNat 1384887, Int.negSucc 1276632, Int.negSucc 330094, Int.ofNat 1380690, Int.negSucc 408135,
    Int.negSucc 843847, Int.ofNat 550490, Int.ofNat 386013, Int.negSucc 474306, Int.negSucc 77601, Int.ofNat 312644, Int.negSucc 87261, Int.negSucc 127304,
    Int.ofNat 105043, Int.ofNat 6885, Int.negSucc 50221, Int.ofNat 24560, Int.ofNat 5992, Int.negSucc 12688, Int.ofNat 5473, Int.ofNat 910,
    Int.negSucc 2328, Int.ofNat 1229, Int.negSucc 140, Int.negSucc 240, Int.ofNat 200, Int.negSucc 80, Int.ofNat 10, Int.ofNat 9,
    Int.negSucc 8, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1719888888, Int.ofNat 1133826264, Int.ofNat 9979995568, Int.negSucc 35310265088, Int.ofNat 69289381436, Int.negSucc 94593262514, Int.ofNat 95743190312, Int.negSucc 72692610602,
    Int.ofNat 40016119560, Int.negSucc 13832949381, Int.ofNat 713586076, Int.ofNat 2461738702, Int.negSucc 1685299150, Int.ofNat 624442476, Int.negSucc 150557677, Int.ofNat 24174745,
    Int.negSucc 1748957, Int.ofNat 674407, Int.negSucc 1387510, Int.ofNat 1165939, Int.negSucc 1129656, Int.ofNat 954806, Int.negSucc 143746, Int.negSucc 378575,
    Int.ofNat 978737, Int.negSucc 1302019, Int.ofNat 1116269, Int.negSucc 560462, Int.negSucc 296460, Int.ofNat 867909, Int.negSucc 1209706, Int.ofNat 797486,
    Int.ofNat 132571, Int.negSucc 713676, Int.ofNat 852988, Int.negSucc 455243, Int.negSucc 418940, Int.ofNat 826784, Int.negSucc 89644, Int.negSucc 622653,
    Int.ofNat 218317, Int.ofNat 441559, Int.negSucc 289355, Int.negSucc 247931, Int.ofNat 314995, Int.ofNat 20709, Int.negSucc 204931, Int.ofNat 95677,
    Int.ofNat 55083, Int.negSucc 76744, Int.ofNat 18685, Int.ofNat 21506, Int.negSucc 20036, Int.ofNat 3985, Int.ofNat 4634, Int.negSucc 4214,
    Int.ofNat 1197, Int.ofNat 498, Int.negSucc 670, Int.ofNat 310, Int.negSucc 36, Int.negSucc 51, Int.ofNat 44, Int.negSucc 19,
    Int.ofNat 4, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 25385367682, Int.ofNat 52917683671, Int.negSucc 57704428654, Int.ofNat 59898098270, Int.negSucc 52524082191, Int.ofNat 32798422934, Int.negSucc 6751860905, Int.negSucc 14204390965,
    Int.ofNat 22376977236, Int.negSucc 19027101577, Int.ofNat 11122091860, Int.negSucc 4634332235, Int.ofNat 1350056896, Int.negSucc 260704933, Int.ofNat 29245458, Int.ofNat 230043,
    Int.negSucc 269704, Int.negSucc 795983, Int.ofNat 222101, Int.ofNat 256666, Int.negSucc 311646, Int.ofNat 763645, Int.negSucc 882590, Int.ofNat 733906,
    Int.negSucc 525917, Int.ofNat 40371, Int.ofNat 413446, Int.negSucc 794049, Int.ofNat 763913, Int.negSucc 520034, Int.ofNat 41935, Int.ofNat 535849,
    Int.negSucc 668177, Int.ofNat 409521, Int.negSucc 24579, Int.negSucc 362356, Int.ofNat 467544, Int.negSucc 23480, Int.negSucc 344714, Int.ofNat 48528,
    Int.ofNat 303672, Int.negSucc 69149, Int.negSucc 306724, Int.ofNat 210754, Int.ofNat 139901, Int.negSucc 233213, Int.ofNat 46346, Int.ofNat 108355,
    Int.negSucc 89427, Int.ofNat 890, Int.ofNat 40057, Int.negSucc 25000, Int.negSucc 378, Int.ofNat 9611, Int.negSucc 6020, Int.ofNat 690,
    Int.ofNat 1461, Int.negSucc 1190, Int.ofNat 392, Int.ofNat 52, Int.negSucc 138, Int.ofNat 85, Int.negSucc 29, Int.ofNat 2,
    Int.ofNat 4, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 11323534497, Int.negSucc 22735962462, Int.ofNat 19904752930, Int.negSucc 8406052815, Int.negSucc 12807668924, Int.ofNat 36283283458, Int.negSucc 50525375156, Int.ofNat 49109916898,
    Int.negSucc 35475377175, Int.ofNat 18971677349, Int.negSucc 7073960005, Int.ofNat 1472888976, Int.ofNat 79627520, Int.negSucc 171031525, Int.ofNat 61365597, Int.negSucc 13184282,
    Int.ofNat 1586814, Int.negSucc 240443, Int.ofNat 729502, Int.negSucc 555267, Int.ofNat 388637, Int.negSucc 326402, Int.negSucc 40848, Int.ofNat 291467,
    Int.negSucc 507175, Int.ofNat 590621, Int.negSucc 526472, Int.ofNat 240098, Int.ofNat 127013, Int.negSucc 367495, Int.ofNat 546417, Int.negSucc 423795,
    Int.ofNat 62801, Int.ofNat 217880, Int.negSucc 322312, Int.ofNat 282695, Int.negSucc 28515, Int.negSucc 203269, Int.ofNat 63214, Int.ofNat 118768,
    Int.ofNat 52335, Int.negSucc 247612, Int.ofNat 66576, Int.ofNat 223880, Int.negSucc 206569, Int.negSucc 32726, Int.ofNat 156433, Int.negSucc 79969,
    Int.negSucc 32948, Int.ofNat 59681, Int.negSucc 22540, Int.negSucc 10905, Int.ofNat 15782, Int.negSucc 6061, Int.negSucc 1581, Int.ofNat 3027,
    Int.negSucc 1511, Int.ofNat 121, Int.ofNat 337, Int.negSucc 262, Int.ofNat 96, Int.negSucc 5, Int.negSucc 17, Int.ofNat 12,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9409650213, Int.negSucc 19803670201, Int.ofNat 23329578628, Int.negSucc 29394912264, Int.ofNat 35021939036, Int.negSucc 35454362446, Int.ofNat 28461270273, Int.negSucc 16811357663,
    Int.ofNat 5970701277, Int.ofNat 330451263, Int.negSucc 2100557365, Int.ofNat 1562485288, Int.negSucc 687881496, Int.ofNat 203097065, Int.negSucc 41644453, Int.ofNat 5630717,
    Int.negSucc 281295, Int.ofNat 139397, Int.negSucc 21087, Int.negSucc 290158, Int.ofNat 299573, Int.negSucc 438787, Int.ofNat 462100, Int.negSucc 366539,
    Int.ofNat 205604, Int.ofNat 16409, Int.negSucc 226244, Int.ofNat 422089, Int.negSucc 395445, Int.ofNat 297701, Int.negSucc 80025, Int.negSucc 188619,
    Int.ofNat 324140, Int.negSucc 269637, Int.ofNat 129144, Int.ofNat 35168, Int.negSucc 184753, Int.ofNat 132432, Int.negSucc 8364, Int.ofNat 47177,
    Int.negSucc 97882, Int.negSucc 57874, Int.ofNat 219161, Int.negSucc 120594, Int.negSucc 104098, Int.ofNat 167206, Int.negSucc 47315, Int.negSucc 66986,
    Int.ofNat 69730, Int.negSucc 12656, Int.negSucc 23510, Int.ofNat 20636, Int.negSucc 4101, Int.negSucc 5026, Int.ofNat 4767, Int.negSucc 1502,
    Int.negSucc 495, Int.ofNat 789, Int.negSucc 403, Int.ofNat 67, Int.ofNat 56, Int.negSucc 56, Int.ofNat 27, Int.negSucc 7,
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7966433576, Int.ofNat 16477764415, Int.negSucc 16928720254, Int.ofNat 14549780486, Int.negSucc 7363518138, Int.negSucc 3381581576, Int.ofNat 13194569437, Int.negSucc 17584993467,
    Int.ofNat 15604642594, Int.negSucc 10095838202, Int.ofNat 4791006847, Int.negSucc 1600789780, Int.ofNat 334234242, Int.negSucc 24997548, Int.negSucc 8046146, Int.ofNat 3679693,
    Int.negSucc 818385, Int.ofNat 174731, Int.negSucc 386203, Int.ofNat 301643, Int.negSucc 164172, Int.ofNat 98902, Int.ofNat 68469, Int.negSucc 212749,
    Int.ofNat 306318, Int.negSucc 324966, Int.ofNat 295090, Int.negSucc 138205, Int.negSucc 44771, Int.ofNat 188669, Int.negSucc 289221, Int.ofNat 273922,
    Int.negSucc 123395, Int.negSucc 41721, Int.ofNat 140391, Int.negSucc 195656, Int.ofNat 137926, Int.negSucc 7994, Int.negSucc 36073, Int.ofNat 33090,
    Int.negSucc 107048, Int.ofNat 147618, Int.negSucc 16902, Int.negSucc 146843, Int.ofNat 138594, Int.ofNat 2548, Int.negSucc 92276, Int.ofNat 63292,
    Int.ofNat 5394, Int.negSucc 34208, Int.ofNat 20358, Int.ofNat 719, Int.negSucc 8386, Int.ofNat 5311, Int.negSucc 668, Int.negSucc 1273,
    Int.ofNat 1070, Int.negSucc 363, Int.negSucc 42, Int.ofNat 124, Int.negSucc 76, Int.ofNat 25, Int.negSucc 1, Int.negSucc 4,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc5_p7 : List (List Int) := [
  [
    Int.negSucc 2336857229, Int.ofNat 4882939110, Int.negSucc 5931482878, Int.ofNat 8383112678, Int.negSucc 11703051511, Int.ofNat 14075218885, Int.negSucc 13752706661, Int.ofNat 10610473978,
    Int.negSucc 6249865937, Int.ofNat 2610248248, Int.negSucc 598297717, Int.negSucc 72774436, Int.ofNat 125701692, Int.negSucc 54765095, Int.ofNat 14292439, Int.negSucc 2494935,
    Int.ofNat 184603, Int.ofNat 24653, Int.negSucc 55304, Int.ofNat 215651, Int.negSucc 238353, Int.ofNat 283905, Int.negSucc 276199, Int.ofNat 216763,
    Int.negSucc 110268, Int.negSucc 18100, Int.ofNat 131500, Int.negSucc 245189, Int.ofNat 243674, Int.negSucc 200614, Int.ofNat 88430, Int.ofNat 56965,
    Int.negSucc 166128, Int.ofNat 188054, Int.negSucc 139970, Int.ofNat 56267, Int.ofNat 61457, Int.negSucc 113147, Int.ofNat 92247, Int.negSucc 74423,
    Int.ofNat 40870, Int.ofNat 59943, Int.negSucc 137654, Int.ofNat 81630, Int.ofNat 45034, Int.negSucc 97013, Int.ofNat 45276, Int.ofNat 22832,
    Int.negSucc 39809, Int.ofNat 16626, Int.ofNat 6234, Int.negSucc 11021, Int.ofNat 5019, Int.ofNat 584, Int.negSucc 2083, Int.ofNat 1215,
    Int.negSucc 196, Int.negSucc 211, Int.ofNat 196, Int.negSucc 80, Int.ofNat 8, Int.ofNat 12, Int.negSucc 10, Int.ofNat 4,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2466564410, Int.negSucc 5102953132, Int.ofNat 5444765397, Int.negSucc 5451603107, Int.ofNat 4495712125, Int.negSucc 2407673332, Int.negSucc 134330885, Int.ofNat 2012730788,
    Int.negSucc 2565617351, Int.ofNat 2027037259, Int.negSucc 1133420931, Int.ofNat 455641477, Int.negSucc 128042579, Int.ofNat 23531689, Int.negSucc 2191488, Int.negSucc 339164,
    Int.ofNat 295869, Int.negSucc 178569, Int.ofNat 217634, Int.negSucc 174953, Int.ofNat 100475, Int.negSucc 36904, Int.negSucc 54721, Int.ofNat 134870,
    Int.negSucc 193085, Int.ofNat 203489, Int.negSucc 184350, Int.ofNat 103592, Int.negSucc 1294, Int.negSucc 93506, Int.ofNat 163193, Int.negSucc 177430,
    Int.ofNat 121364, Int.negSucc 28817, Int.negSucc 53754, Int.ofNat 117663, Int.negSucc 123235, Int.ofNat 66127, Int.negSucc 3580, Int.negSucc 42906,
    Int.ofNat 88051, Int.negSucc 92424, Int.ofNat 18417, Int.ofNat 70388, Int.negSucc 81538, Int.ofNat 19706, Int.ofNat 35419, Int.negSucc 38034,
    Int.ofNat 9870, Int.ofNat 10700, Int.negSucc 11791, Int.ofNat 3928, Int.ofNat 1682, Int.negSucc 2527, Int.ofNat 1184, Int.negSucc 35,
    Int.negSucc 319, Int.ofNat 228, Int.negSucc 75, Int.negSucc 3, Int.ofNat 19, Int.negSucc 12, Int.ofNat 4, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 311615505, Int.negSucc 651783241, Int.ofNat 747275072, Int.negSucc 925209851, Int.ofNat 1164216248, Int.negSucc 1367161541, Int.ofNat 1396868052, Int.negSucc 1186639795,
    Int.ofNat 812517152, Int.negSucc 435653217, Int.ofNat 176365800, Int.negSucc 51016722, Int.ofNat 9547296, Int.negSucc 776743, Int.negSucc 215018, Int.ofNat 132264,
    Int.negSucc 32173, Int.negSucc 20642, Int.ofNat 60529, Int.negSucc 134614, Int.ofNat 155396, Int.negSucc 184545, Int.ofNat 172394, Int.negSucc 139787,
    Int.ofNat 79929, Int.negSucc 1138, Int.negSucc 66152, Int.ofNat 136680, Int.negSucc 149423, Int.ofNat 139211, Int.negSucc 81084, Int.ofNat 2186,
    Int.ofNat 71183, Int.negSucc 113003, Int.ofNat 108065, Int.negSucc 70122, Int.negSucc 395, Int.ofNat 56526, Int.negSucc 76597, Int.ofNat 68701,
    Int.negSucc 33163, Int.negSucc 28331, Int.ofNat 71801, Int.negSucc 53650, Int.negSucc 3940, Int.ofNat 40346, Int.negSucc 31167, Int.ofNat 2514,
    Int.ofNat 13654, Int.negSucc 11308, Int.ofNat 2477, Int.ofNat 2650, Int.negSucc 2791, Int.ofNat 1070, Int.ofNat 138, Int.negSucc 418,
    Int.ofNat 253, Int.negSucc 66, Int.negSucc 17, Int.ofNat 27, Int.negSucc 15, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 300303148, Int.ofNat 595984881, Int.negSucc 581197918, Int.ofNat 552802601, Int.negSucc 504057325, Int.ofNat 427786360, Int.negSucc 325006036, Int.ofNat 211724775,
    Int.negSucc 113079190, Int.ofNat 47076919, Int.negSucc 14312007, Int.ofNat 2868183, Int.negSucc 320362, Int.ofNat 39746, Int.negSucc 83778, Int.ofNat 123841,
    Int.negSucc 140533, Int.ofNat 142422, Int.negSucc 137681, Int.ofNat 116159, Int.negSucc 75729, Int.ofNat 32900, Int.ofNat 24605, Int.negSucc 71881,
    Int.ofNat 112012, Int.negSucc 127813, Int.ofNat 118491, Int.negSucc 83912, Int.ofNat 25912, Int.ofNat 31181, Int.negSucc 81957, Int.ofNat 103840,
    Int.negSucc 90470, Int.ofNat 48950, Int.ofNat 5080, Int.negSucc 52917, Int.ofNat 75686, Int.negSucc 61547, Int.ofNat 25662, Int.ofNat 15130,
    Int.negSucc 48527, Int.ofNat 54544, Int.negSucc 23046, Int.negSucc 20489, Int.ofNat 37726, Int.negSucc 21155, Int.negSucc 4122, Int.ofNat 14746,
    Int.negSucc 9678, Int.ofNat 842, Int.ofNat 3374, Int.negSucc 2831, Int.ofNat 871, Int.ofNat 312, Int.negSucc 497, Int.ofNat 265,
    Int.negSucc 52, Int.negSucc 30, Int.ofNat 34, Int.negSucc 17, Int.ofNat 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 70217375, Int.negSucc 137081082, Int.ofNat 127162844, Int.negSucc 111215117, Int.ofNat 90301284, Int.negSucc 66462226, Int.ofNat 42894664, Int.negSucc 23304915,
    Int.ofNat 10139953, Int.negSucc 3339987, Int.ofNat 803701, Int.negSucc 191807, Int.ofNat 110334, Int.negSucc 103773, Int.ofNat 92864, Int.negSucc 68383,
    Int.ofNat 41099, Int.negSucc 5256, Int.negSucc 25628, Int.ofNat 63465, Int.negSucc 85983, Int.ofNat 105928, Int.negSucc 106016, Int.ofNat 92945,
    Int.negSucc 64178, Int.ofNat 21884, Int.ofNat 19641, Int.negSucc 61863, Int.ofNat 82283, Int.negSucc 86186, Int.ofNat 64196, Int.negSucc 25781,
    Int.negSucc 17504, Int.ofNat 52168, Int.negSucc 64616, Int.ofNat 54356, Int.negSucc 22269, Int.negSucc 14009, Int.ofNat 38749, Int.negSucc 44248,
    Int.ofNat 28670, Int.ofNat 1867, Int.negSucc 27534, Int.ofNat 29406, Int.negSucc 10434, Int.negSucc 8907, Int.ofNat 13964, Int.negSucc 7232,
    Int.negSucc 741, Int.ofNat 3770, Int.negSucc 2640, Int.ofNat 603, Int.ofNat 469, Int.negSucc 547, Int.ofNat 261, Int.negSucc 35,
    Int.negSucc 44, Int.ofNat 40, Int.negSucc 18, Int.ofNat 4, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 10175305, Int.ofNat 19627756, Int.negSucc 17556001, Int.ofNat 14442636, Int.negSucc 10753464, Int.ofNat 7077570, Int.negSucc 3977376, Int.ofNat 1828955,
    Int.negSucc 650072, Int.ofNat 172533, Int.negSucc 33917, Int.ofNat 3250, Int.ofNat 15126, Int.negSucc 31484, Int.ofNat 50113, Int.negSucc 66178,
    Int.ofNat 77922, Int.negSucc 85358, Int.ofNat 83158, Int.negSucc 75946, Int.ofNat 55877, Int.negSucc 33289, Int.ofNat 1575, Int.ofNat 27082,
    Int.negSucc 53132, Int.ofNat 69315, Int.negSucc 70388, Int.ofNat 59640, Int.negSucc 32248, Int.ofNat 1874, Int.ofNat 30065, Int.negSucc 50394,
    Int.ofNat 54225, Int.negSucc 41412, Int.ofNat 15202, Int.ofNat 12968, Int.negSucc 33817, Int.ofNat 37715, Int.negSucc 25797, Int.ofNat 4546,
    Int.ofNat 16341, Int.negSucc 25805, Int.ofNat 18338, Int.negSucc 1239, Int.negSucc 11213, Int.ofNat 11656, Int.negSucc 4439, Int.negSucc 2040,
    Int.ofNat 3799, Int.negSucc 2249, Int.ofNat 298, Int.ofNat 592, Int.negSucc 562, Int.ofNat 240, Int.negSucc 14, Int.negSucc 56,
    Int.ofNat 45, Int.negSucc 19, Int.ofNat 3, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1059226, Int.negSucc 2018229, Int.ofNat 1739796, Int.negSucc 1340538, Int.ofNat 903106, Int.negSucc 508871, Int.ofNat 217744, Int.negSucc 44722,
    Int.negSucc 33351, Int.ofNat 60255, Int.negSucc 67541, Int.ofNat 70820, Int.negSucc 70995, Int.ofNat 68908, Int.negSucc 62640, Int.ofNat 52779,
    Int.negSucc 38517, Int.ofNat 21145, Int.negSucc 1265, Int.negSucc 18964, Int.ofNat 37438, Int.negSucc 51366, Int.ofNat 58577, Int.negSucc 57011,
    Int.ofNat 46474, Int.negSucc 28134, Int.ofNat 4852, Int.ofNat 18174, Int.negSucc 36672, Int.ofNat 44890, Int.negSucc 41806, Int.ofNat 27206,
    Int.negSucc 5986, Int.negSucc 14926, Int.ofNat 29143, Int.negSucc 31526, Int.ofNat 22070, Int.negSucc 5258, Int.negSucc 10950, Int.ofNat 20000,
    Int.negSucc 18362, Int.ofNat 7606, Int.ofNat 4964, Int.negSucc 11066, Int.ofNat 8434, Int.negSucc 1791, Int.negSucc 2880, Int.ofNat 3484,
    Int.negSucc 1723, Int.negSucc 3, Int.ofNat 670, Int.negSucc 540, Int.ofNat 205, Int.ofNat 7, Int.negSucc 65, Int.ofNat 47,
    Int.negSucc 19, Int.ofNat 3, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 65956, Int.ofNat 121932, Int.negSucc 94664, Int.ofNat 57693, Int.negSucc 20422, Int.negSucc 9003, Int.ofNat 26482, Int.negSucc 32946,
    Int.ofNat 31851, Int.negSucc 27317, Int.ofNat 20736, Int.negSucc 13264, Int.ofNat 4261, Int.ofNat 5142, Int.negSucc 15393, Int.ofNat 24895,
    Int.negSucc 33609, Int.ofNat 39796, Int.negSucc 43027, Int.ofNat 42056, Int.negSucc 36567, Int.ofNat 26709, Int.negSucc 13112, Int.negSucc 2242,
    Int.ofNat 17348, Int.negSucc 29210, Int.ofNat 35561, Int.negSucc 34649, Int.ofNat 26416, Int.negSucc 12546, Int.negSucc 3526, Int.ofNat 17585,
    Int.negSucc 25515, Int.ofNat 25113, Int.negSucc 16894, Int.ofNat 3938, Int.ofNat 8659, Int.negSucc 16058, Int.ofNat 15867, Int.negSucc 9098,
    Int.negSucc 490, Int.ofNat 7751, Int.negSucc 9059, Int.ofNat 5013, Int.ofNat 318, Int.negSucc 3191, Int.ofNat 2901, Int.negSucc 1143,
    Int.negSucc 262, Int.ofNat 693, Int.negSucc 486, Int.ofNat 158, Int.ofNat 29, Int.negSucc 71, Int.ofNat 47, Int.negSucc 18,
    Int.ofNat 2, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc5_p8 : List (List Int) := [
  [
    Int.ofNat 8357, Int.negSucc 16476, Int.ofNat 15073, Int.negSucc 14186, Int.ofNat 13555, Int.negSucc 14826, Int.ofNat 16843, Int.negSucc 20582,
    Int.ofNat 24087, Int.negSucc 28463, Int.ofNat 31702, Int.negSucc 35181, Int.ofNat 36760, Int.negSucc 37753, Int.ofNat 36155, Int.negSucc 33112,
    Int.ofNat 27284, Int.negSucc 19644, Int.ofNat 10068, Int.ofNat 584, Int.negSucc 11024, Int.ofNat 20515, Int.negSucc 26933, Int.ofNat 29975,
    Int.negSucc 28066, Int.ofNat 21970, Int.negSucc 12042, Int.ofNat 425, Int.ofNat 10626, Int.negSucc 18611, Int.ofNat 21524, Int.negSucc 18800,
    Int.ofNat 11194, Int.negSucc 1269, Int.negSucc 7880, Int.ofNat 13222, Int.negSucc 13213, Int.ofNat 8386, Int.negSucc 1258, Int.negSucc 4951,
    Int.ofNat 7639, Int.negSucc 6098, Int.ofNat 2020, Int.ofNat 1670, Int.negSucc 3015, Int.ofNat 2166, Int.negSucc 593, Int.negSucc 449,
    Int.ofNat 663, Int.negSucc 407, Int.ofNat 107, Int.ofNat 48, Int.negSucc 73, Int.ofNat 45, Int.negSucc 15, Int.ofNat 0,
    Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 11798, Int.ofNat 23467, Int.negSucc 23444, Int.ofNat 23210, Int.negSucc 23084, Int.ofNat 22751, Int.negSucc 22343, Int.ofNat 21579,
    Int.negSucc 20402, Int.ofNat 18706, Int.negSucc 16274, Int.ofNat 13258, Int.negSucc 9305, Int.ofNat 4900, Int.ofNat 332, Int.negSucc 5540,
    Int.ofNat 10975, Int.negSucc 15512, Int.ofNat 19208, Int.negSucc 20976, Int.ofNat 20795, Int.negSucc 18132, Int.ofNat 13219, Int.negSucc 6546,
    Int.negSucc 1121, Int.ofNat 8323, Int.negSucc 14028, Int.ofNat 16729, Int.negSucc 16083, Int.ofNat 11917, Int.negSucc 5402, Int.negSucc 1888,
    Int.ofNat 7955, Int.negSucc 11077, Int.ofNat 10588, Int.negSucc 6825, Int.ofNat 1459, Int.ofNat 3433, Int.negSucc 6047, Int.ofNat 5716,
    Int.negSucc 3096, Int.negSucc 138, Int.ofNat 2245, Int.negSucc 2485, Int.ofNat 1407, Int.negSucc 138, Int.negSucc 549, Int.ofNat 587,
    Int.negSucc 314, Int.ofNat 56, Int.ofNat 62, Int.negSucc 71, Int.ofNat 40, Int.negSucc 13, Int.negSucc 0, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1332, Int.negSucc 2335, Int.ofNat 1954, Int.negSucc 899, Int.negSucc 154, Int.ofNat 1925, Int.negSucc 3585, Int.ofNat 5992,
    Int.negSucc 8092, Int.ofNat 10882, Int.negSucc 13058, Int.ofNat 15707, Int.negSucc 17345, Int.ofNat 19043, Int.negSucc 19336, Int.ofNat 19150,
    Int.negSucc 17367, Int.ofNat 14668, Int.negSucc 10650, Int.ofNat 5723, Int.negSucc 405, Int.negSucc 5118, Int.ofNat 9612, Int.negSucc 13099,
    Int.ofNat 14318, Int.negSucc 13608, Int.ofNat 10554, Int.negSucc 5960, Int.ofNat 588, Int.ofNat 4464, Int.negSucc 7974, Int.ofNat 9309,
    Int.negSucc 8108, Int.ofNat 4969, Int.negSucc 885, Int.negSucc 2759, Int.ofNat 4855, Int.negSucc 4882, Int.ofNat 3180, Int.negSucc 716,
    Int.negSucc 1339, Int.ofNat 2186, Int.negSucc 1777, Int.ofNat 732, Int.ofNat 181, Int.negSucc 564, Int.ofNat 480, Int.negSucc 219,
    Int.ofNat 13, Int.ofNat 69, Int.negSucc 66, Int.ofNat 34, Int.negSucc 9, Int.negSucc 1, Int.ofNat 3, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5158, Int.negSucc 10315, Int.ofNat 10534, Int.negSucc 10745, Int.ofNat 11111, Int.negSucc 11447, Int.ofNat 11804, Int.negSucc 12089,
    Int.ofNat 12189, Int.negSucc 12154, Int.ofNat 11676, Int.negSucc 10998, Int.ofNat 9633, Int.negSucc 8051, Int.ofNat 5668, Int.negSucc 3184,
    Int.ofNat 62, Int.ofNat 2835, Int.negSucc 5847, Int.ofNat 8132, Int.negSucc 9769, Int.ofNat 10227, Int.negSucc 9444, Int.ofNat 7493,
    Int.negSucc 4404, Int.ofNat 927, Int.ofNat 2707, Int.negSucc 5453, Int.ofNat 7107, Int.negSucc 7065, Int.ofNat 5565, Int.negSucc 2951,
    Int.negSucc 61, Int.ofNat 2568, Int.negSucc 4017, Int.ofNat 3998, Int.negSucc 2799, Int.ofNat 956, Int.ofNat 739, Int.negSucc 1703,
    Int.ofNat 1728, Int.negSucc 1062, Int.ofNat 216, Int.ofNat 360, Int.negSucc 510, Int.ofNat 360, Int.negSucc 133, Int.negSucc 20,
    Int.ofNat 71, Int.negSucc 57, Int.ofNat 28, Int.negSucc 6, Int.negSucc 2, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2201, Int.ofNat 4216, Int.negSucc 4098, Int.ofNat 3589, Int.negSucc 3166, Int.ofNat 2311, Int.negSucc 1582, Int.ofNat 375,
    Int.ofNat 635, Int.negSucc 2134, Int.ofNat 3325, Int.negSucc 4937, Int.ofNat 6091, Int.negSucc 7478, Int.ofNat 8249, Int.negSucc 8950,
    Int.ofNat 8935, Int.negSucc 8509, Int.ofNat 7427, Int.negSucc 5727, Int.ofNat 3675, Int.negSucc 1124, Int.negSucc 1239, Int.ofNat 3601,
    Int.negSucc 5190, Int.ofNat 6137, Int.negSucc 6030, Int.ofNat 5002, Int.negSucc 3251, Int.ofNat 1034, Int.ofNat 1045, Int.negSucc 2678,
    Int.ofNat 3420, Int.negSucc 3232, Int.ofNat 2249, Int.negSucc 855, Int.negSucc 462, Int.ofNat 1308, Int.negSucc 1496, Int.ofNat 1118,
    Int.negSucc 467, Int.negSucc 116, Int.ofNat 414, Int.negSucc 412, Int.ofNat 243, Int.negSucc 62, Int.negSucc 42, Int.ofNat 66,
    Int.negSucc 47, Int.ofNat 21, Int.negSucc 3, Int.negSucc 2, Int.ofNat 3, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1583, Int.ofNat 3221, Int.negSucc 3407, Int.ofNat 3707, Int.negSucc 4096, Int.ofNat 4612, Int.negSucc 5125, Int.ofNat 5773,
    Int.negSucc 6272, Int.ofNat 6898, Int.negSucc 7181, Int.ofNat 7552, Int.negSucc 7373, Int.ofNat 7222, Int.negSucc 6375, Int.ofNat 5511,
    Int.negSucc 3970, Int.ofNat 2444, Int.negSucc 510, Int.negSucc 1260, Int.ofNat 2939, Int.negSucc 4228, Int.ofNat 4897, Int.negSucc 5034,
    Int.ofNat 4320, Int.negSucc 3217, Int.ofNat 1552, Int.ofNat 41, Int.negSucc 1537, Int.ofNat 2474, Int.negSucc 2799, Int.ofNat 2486,
    Int.negSucc 1637, Int.ofNat 607, Int.ofNat 400, Int.negSucc 1035, Int.ofNat 1244, Int.negSucc 1017, Int.ofNat 549, Int.negSucc 55,
    Int.negSucc 278, Int.ofNat 380, Int.negSucc 297, Int.ofNat 141, Int.negSucc 10, Int.negSucc 52, Int.ofNat 58, Int.negSucc 37,
    Int.ofNat 14, Int.negSucc 1, Int.negSucc 3, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1594, Int.negSucc 3104, Int.ofNat 3136, Int.negSucc 2992, Int.ofNat 2961, Int.negSucc 2735, Int.ofNat 2614, Int.negSucc 2276,
    Int.ofNat 2030, Int.negSucc 1553, Int.ofNat 1154, Int.negSucc 539, Int.negSucc 7, Int.ofNat 705, Int.negSucc 1331, Int.ofNat 1978,
    Int.negSucc 2532, Int.ofNat 2921, Int.negSucc 3186, Int.ofNat 3110, Int.negSucc 2892, Int.ofNat 2272, Int.negSucc 1554, Int.ofNat 578,
    Int.ofNat 360, Int.negSucc 1227, Int.ofNat 1881, Int.negSucc 2141, Int.ofNat 2100, Int.negSucc 1624, Int.ofNat 973, Int.negSucc 196,
    Int.negSucc 474, Int.ofNat 897, Int.negSucc 1034, Int.ofNat 861, Int.negSucc 521, Int.ofNat 130, Int.ofNat 168, Int.negSucc 310,
    Int.ofNat 296, Int.negSucc 188, Int.ofNat 64, Int.ofNat 21, Int.negSucc 53, Int.ofNat 47, Int.negSucc 27, Int.ofNat 9,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 15, Int.negSucc 37, Int.ofNat 127, Int.negSucc 361, Int.ofNat 592, Int.negSucc 989, Int.ofNat 1329, Int.negSucc 1859,
    Int.ofNat 2250, Int.negSucc 2844, Int.ofNat 3189, Int.negSucc 3723, Int.ofNat 3890, Int.negSucc 4195, Int.ofNat 4048, Int.negSucc 3960,
    Int.ofNat 3423, Int.negSucc 2869, Int.ofNat 2005, Int.negSucc 1096, Int.ofNat 148, Int.ofNat 794, Int.negSucc 1472, Int.ofNat 2048,
    Int.negSucc 2176, Int.ofNat 2141, Int.negSucc 1715, Int.ofNat 1180, Int.negSucc 517, Int.negSucc 99, Int.ofNat 563, Int.negSucc 846,
    Int.ofNat 870, Int.negSucc 730, Int.ofNat 443, Int.negSucc 146, Int.negSucc 105, Int.ofNat 241, Int.negSucc 263, Int.ofNat 197,
    Int.negSucc 98, Int.ofNat 12, Int.ofNat 36, Int.negSucc 47, Int.ofNat 35, Int.negSucc 18, Int.ofNat 4, Int.ofNat 1,
    Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc5_p9 : List (List Int) := [
  [
    Int.negSucc 640, Int.ofNat 1270, Int.negSucc 1351, Int.ofNat 1413, Int.negSucc 1550, Int.ofNat 1674, Int.negSucc 1837, Int.ofNat 1994,
    Int.negSucc 2133, Int.ofNat 2272, Int.negSucc 2320, Int.ofNat 2370, Int.negSucc 2249, Int.ofNat 2139, Int.negSucc 1796, Int.ofNat 1486,
    Int.negSucc 941, Int.ofNat 475, Int.ofNat 143, Int.negSucc 616, Int.ofNat 1088, Int.negSucc 1360, Int.ofNat 1471, Int.negSucc 1401,
    Int.ofNat 1104, Int.negSucc 752, Int.ofNat 251, Int.ofNat 128, Int.negSucc 496, Int.ofNat 646, Int.negSucc 676, Int.ofNat 554,
    Int.negSucc 337, Int.ofNat 125, Int.ofNat 81, Int.negSucc 184, Int.ofNat 222, Int.negSucc 181, Int.ofNat 110, Int.negSucc 35,
    Int.negSucc 17, Int.ofNat 39, Int.negSucc 38, Int.ofNat 25, Int.negSucc 11, Int.ofNat 1, Int.ofNat 2, Int.negSucc 2,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 319, Int.negSucc 597, Int.ofNat 606, Int.negSucc 529, Int.ofNat 507, Int.negSucc 391, Int.ofNat 338, Int.negSucc 182,
    Int.ofNat 100, Int.ofNat 91, Int.negSucc 196, Int.ofNat 404, Int.negSucc 516, Int.ofNat 705, Int.negSucc 799, Int.ofNat 920,
    Int.negSucc 962, Int.ofNat 966, Int.negSucc 924, Int.ofNat 787, Int.negSucc 652, Int.ofNat 402, Int.negSucc 203, Int.negSucc 68,
    Int.ofNat 259, Int.negSucc 433, Int.ofNat 530, Int.negSucc 529, Int.ofNat 484, Int.negSucc 338, Int.ofNat 198, Int.negSucc 31,
    Int.negSucc 93, Int.ofNat 165, Int.negSucc 190, Int.ofNat 158, Int.negSucc 106, Int.ofNat 44, Int.ofNat 2, Int.negSucc 29,
    Int.ofNat 35, Int.negSucc 27, Int.ofNat 15, Int.negSucc 5, Int.negSucc 0, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 77, Int.negSucc 177, Int.ofNat 215, Int.negSucc 301, Int.ofNat 389, Int.negSucc 536, Int.ofNat 659, Int.negSucc 853,
    Int.ofNat 985, Int.negSucc 1197, Int.ofNat 1295, Int.negSucc 1476, Int.ofNat 1493, Int.negSucc 1581, Int.ofNat 1472, Int.negSucc 1413,
    Int.ofNat 1167, Int.negSucc 951, Int.ofNat 614, Int.negSucc 296, Int.negSucc 25, Int.ofNat 325, Int.negSucc 512, Int.ofNat 671,
    Int.negSucc 661, Int.ofNat 631, Int.negSucc 473, Int.ofNat 322, Int.negSucc 138, Int.negSucc 9, Int.ofNat 110, Int.negSucc 172,
    Int.ofNat 172, Int.negSucc 151, Int.ofNat 97, Int.negSucc 50, Int.ofNat 6, Int.ofNat 18, Int.negSucc 29, Int.ofNat 26,
    Int.negSucc 18, Int.ofNat 9, Int.negSucc 2, Int.negSucc 1, Int.ofNat 2, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 160, Int.ofNat 317, Int.negSucc 355, Int.ofNat 388, Int.negSucc 455, Int.ofNat 521, Int.negSucc 604, Int.ofNat 693,
    Int.negSucc 771, Int.ofNat 862, Int.negSucc 907, Int.ofNat 970, Int.negSucc 948, Int.ofNat 949, Int.negSucc 834, Int.ofNat 749,
    Int.negSucc 545, Int.ofNat 384, Int.negSucc 138, Int.negSucc 46, Int.ofNat 248, Int.negSucc 377, Int.ofNat 451, Int.negSucc 469,
    Int.ofNat 395, Int.negSucc 314, Int.ofNat 160, Int.negSucc 58, Int.negSucc 63, Int.ofNat 111, Int.negSucc 139, Int.ofNat 126,
    Int.negSucc 87, Int.ofNat 55, Int.negSucc 10, Int.negSucc 7, Int.ofNat 23, Int.negSucc 22, Int.ofNat 18, Int.negSucc 10,
    Int.ofNat 4, Int.negSucc 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 65, Int.negSucc 117, Int.ofNat 134, Int.negSucc 126, Int.ofNat 146, Int.negSucc 141, Int.ofNat 162, Int.negSucc 158,
    Int.ofNat 176, Int.negSucc 168, Int.ofNat 175, Int.negSucc 161, Int.ofNat 150, Int.negSucc 125, Int.ofNat 90, Int.negSucc 56,
    Int.ofNat 2, Int.ofNat 32, Int.negSucc 91, Int.ofNat 111, Int.negSucc 150, Int.ofNat 140, Int.negSucc 139, Int.ofNat 100,
    Int.negSucc 59, Int.ofNat 16, Int.ofNat 37, Int.negSucc 55, Int.ofNat 84, Int.negSucc 68, Int.ofNat 60, Int.negSucc 33,
    Int.ofNat 9, Int.ofNat 4, Int.negSucc 19, Int.ofNat 17, Int.negSucc 17, Int.ofNat 10, Int.negSucc 5, Int.ofNat 1,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 17, Int.negSucc 44, Int.ofNat 45, Int.negSucc 65, Int.ofNat 73, Int.negSucc 103, Int.ofNat 117, Int.negSucc 155,
    Int.ofNat 169, Int.negSucc 209, Int.ofNat 218, Int.negSucc 253, Int.ofNat 249, Int.negSucc 267, Int.ofNat 246, Int.negSucc 239,
    Int.ofNat 201, Int.negSucc 166, Int.ofNat 118, Int.negSucc 63, Int.ofNat 20, Int.ofNat 34, Int.negSucc 59, Int.ofNat 94,
    Int.negSucc 95, Int.ofNat 98, Int.negSucc 82, Int.ofNat 60, Int.negSucc 41, Int.ofNat 14, Int.negSucc 0, Int.negSucc 14,
    Int.ofNat 18, Int.negSucc 18, Int.ofNat 16, Int.negSucc 10, Int.ofNat 6, Int.negSucc 2, Int.negSucc 0, Int.ofNat 1,
    Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 35, Int.ofNat 74, Int.negSucc 82, Int.ofNat 96, Int.negSucc 113, Int.ofNat 138, Int.negSucc 160, Int.ofNat 192,
    Int.negSucc 213, Int.ofNat 247, Int.negSucc 259, Int.ofNat 286, Int.negSucc 279, Int.ofNat 288, Int.negSucc 257, Int.ofNat 239,
    Int.negSucc 184, Int.ofNat 142, Int.negSucc 76, Int.ofNat 21, Int.ofNat 33, Int.negSucc 77, Int.ofNat 100, Int.negSucc 117,
    Int.ofNat 103, Int.negSucc 91, Int.ofNat 58, Int.negSucc 35, Int.ofNat 7, Int.ofNat 8, Int.negSucc 17, Int.ofNat 21,
    Int.negSucc 16, Int.ofNat 13, Int.negSucc 7, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 20, Int.negSucc 40, Int.ofNat 48, Int.negSucc 54, Int.ofNat 67, Int.negSucc 80, Int.ofNat 97, Int.negSucc 115,
    Int.ofNat 131, Int.negSucc 150, Int.ofNat 160, Int.negSucc 175, Int.ofNat 172, Int.negSucc 176, Int.ofNat 157, Int.negSucc 145,
    Int.ofNat 108, Int.negSucc 82, Int.ofNat 38, Int.negSucc 6, Int.negSucc 30, Int.ofNat 53, Int.negSucc 68, Int.ofNat 73,
    Int.negSucc 62, Int.ofNat 52, Int.negSucc 28, Int.ofNat 15, Int.ofNat 4, Int.negSucc 9, Int.ofNat 14, Int.negSucc 13,
    Int.ofNat 8, Int.negSucc 6, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LL_ccc5_M : List (List Int) := st_LL_ccc5_p0 ++ st_LL_ccc5_p1 ++ st_LL_ccc5_p2 ++ st_LL_ccc5_p3 ++ st_LL_ccc5_p4 ++ st_LL_ccc5_p5 ++ st_LL_ccc5_p6 ++ st_LL_ccc5_p7 ++ st_LL_ccc5_p8 ++ st_LL_ccc5_p9
def st_LL_ccc5 : List (List Int) × Nat := (st_LL_ccc5_M, 955584484891673)
private theorem cert_LL_ccc5_s0 :
    bsCheckConv80Slice (bsPrepC2 true 20 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 0 (st_LL_ccc5).1 872168376182714 = true := by decide +kernel
private theorem cert_LL_ccc5_s1 :
    bsCheckConv80Slice (bsPrepC2 true 20 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 16 (st_LL_ccc5).1 28278325819 = true := by decide +kernel
private theorem cert_LL_ccc5_s2 :
    bsCheckConv80Slice (bsPrepC2 true 20 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 32 (st_LL_ccc5).1 2087605790 = true := by decide +kernel
private theorem cert_LL_ccc5_s3 :
    bsCheckConv80Slice (bsPrepC2 true 20 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 48 (st_LL_ccc5).1 37103474 = true := by decide +kernel
private theorem cert_LL_ccc5_s4 :
    bsCheckConv80Slice (bsPrepC2 true 20 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 64 (st_LL_ccc5).1 218830 = true := by decide +kernel
private theorem cert_LL_ccc5_sj :
    bsCheckConv80Join (bsPrepC2 true 20 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) st_LL_ccc5 872168376182714 28278325819 2087605790 37103474 218830 = true := by decide +kernel

theorem cert_LL_ccc5 :
    bTube2DEq (fStageC2Chunk true 20 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      st_LL_ccc5 = true :=
  cert_fStageC2Chunk_split5 true 20 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs st_LL_ccc5
    872168376182714 28278325819 2087605790 37103474 218830 cert_LL_ccc5_s0 cert_LL_ccc5_s1 cert_LL_ccc5_s2 cert_LL_ccc5_s3 cert_LL_ccc5_s4 cert_LL_ccc5_sj

end TruthMines.UnconditionalPrimeGaps

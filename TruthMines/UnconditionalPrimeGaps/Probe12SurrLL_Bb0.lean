import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_bxc4_p0 : List (List Int) := [
  [
    Int.negSucc 3516063714616, Int.ofNat 7187574946540, Int.negSucc 6916481611172, Int.ofNat 5025785546881, Int.negSucc 1611810596673, Int.negSucc 1677887741830, Int.ofNat 3156542614111, Int.negSucc 2575092182063,
    Int.ofNat 1046430231191, Int.ofNat 171486007184, Int.negSucc 599691548759, Int.ofNat 485427046657, Int.negSucc 242470547230, Int.ofNat 83494296473, Int.negSucc 20557421206, Int.ofNat 3808917326,
    Int.negSucc 504360921, Int.negSucc 24025251, Int.ofNat 65006256, Int.negSucc 35276682, Int.negSucc 29864649, Int.ofNat 57686437, Int.negSucc 9045915, Int.negSucc 34701165,
    Int.ofNat 21718655, Int.ofNat 7598415, Int.negSucc 14372716, Int.ofNat 4945186, Int.ofNat 4035207, Int.negSucc 6241910, Int.ofNat 1511834, Int.ofNat 3641444,
    Int.negSucc 2619143, Int.negSucc 1212213, Int.ofNat 1893911, Int.ofNat 43, Int.negSucc 1038921, Int.ofNat 309032, Int.ofNat 522093, Int.negSucc 249576,
    Int.negSucc 266489, Int.ofNat 137981, Int.ofNat 140172, Int.negSucc 71578, Int.negSucc 73399, Int.ofNat 46321, Int.ofNat 36123, Int.negSucc 37529,
    Int.negSucc 14377, Int.ofNat 28656, Int.ofNat 2225, Int.negSucc 14983, Int.ofNat 2135, Int.ofNat 1657, Int.negSucc 1492, Int.ofNat 3866,
    Int.ofNat 107, Int.negSucc 2006, Int.ofNat 148, Int.negSucc 324, Int.ofNat 14, Int.ofNat 307, Int.negSucc 16, Int.ofNat 56,
    Int.negSucc 7, Int.negSucc 14, Int.negSucc 0, Int.negSucc 6, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2658781550306, Int.ofNat 5652333891211, Int.negSucc 5841681007847, Int.ofNat 4462982890990, Int.negSucc 1318630891554, Int.negSucc 2087409502263, Int.ofNat 3914894634580, Int.negSucc 3591253067369,
    Int.ofNat 2025207103186, Int.negSucc 530314059746, Int.negSucc 218991884298, Int.ofNat 328699691081, Int.negSucc 193560603513, Int.ofNat 72117776320, Int.negSucc 18994864939, Int.ofNat 4033240954,
    Int.negSucc 678438178, Int.negSucc 40178589, Int.ofNat 129400057, Int.negSucc 72573182, Int.negSucc 56175492, Int.ofNat 115866744, Int.negSucc 24371826, Int.negSucc 70869263,
    Int.ofNat 53126167, Int.ofNat 11728721, Int.negSucc 35371590, Int.ofNat 16446871, Int.ofNat 9028883, Int.negSucc 17527729, Int.ofNat 5250599, Int.ofNat 9611089,
    Int.negSucc 7944234, Int.negSucc 3172213, Int.ofNat 5848767, Int.ofNat 282948, Int.negSucc 3372662, Int.ofNat 367498, Int.ofNat 1766234, Int.negSucc 240826,
    Int.negSucc 899779, Int.ofNat 53924, Int.ofNat 456328, Int.ofNat 21411, Int.negSucc 234182, Int.negSucc 18426, Int.ofNat 125157, Int.negSucc 6290,
    Int.negSucc 70898, Int.ofNat 22817, Int.ofNat 39900, Int.negSucc 22283, Int.negSucc 19115, Int.ofNat 10471, Int.ofNat 5384, Int.negSucc 767,
    Int.ofNat 1687, Int.negSucc 1249, Int.negSucc 2335, Int.ofNat 253, Int.ofNat 315, Int.ofNat 75, Int.ofNat 314, Int.negSucc 11,
    Int.negSucc 9, Int.negSucc 1, Int.negSucc 25, Int.ofNat 1, Int.negSucc 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1240588912458, Int.negSucc 2101414509588, Int.ofNat 1192639519811, Int.negSucc 357672798919, Int.ofNat 230448030899, Int.negSucc 965056556680, Int.ofNat 2031671795762, Int.negSucc 2645155506456,
    Int.ofNat 2435253137976, Int.negSucc 1663886194611, Int.ofNat 853243179631, Int.negSucc 325725335172, Int.ofNat 91004529762, Int.negSucc 18027447569, Int.ofNat 1746194133, Int.ofNat 698414893,
    Int.negSucc 396344250, Int.negSucc 24304396, Int.ofNat 128602378, Int.negSucc 78986958, Int.negSucc 45171355, Int.ofNat 115788775, Int.negSucc 36132990, Int.negSucc 69695552,
    Int.ofNat 64643536, Int.ofNat 6184952, Int.negSucc 41938452, Int.ofNat 23960812, Int.ofNat 9594443, Int.negSucc 22959544, Int.ofNat 7819704, Int.ofNat 12267124,
    Int.negSucc 11020698, Int.negSucc 4318249, Int.ofNat 8288290, Int.ofNat 968898, Int.negSucc 4957108, Int.negSucc 218994, Int.ofNat 2650084, Int.ofNat 263625,
    Int.negSucc 1330349, Int.negSucc 335486, Int.ofNat 645445, Int.ofNat 297130, Int.negSucc 318912, Int.negSucc 204594, Int.ofNat 178575, Int.ofNat 112744,
    Int.negSucc 123030, Int.negSucc 40687, Int.ofNat 91445, Int.negSucc 4498, Int.negSucc 56335, Int.ofNat 19692, Int.ofNat 19614, Int.negSucc 13844,
    Int.ofNat 3499, Int.ofNat 3129, Int.negSucc 6268, Int.ofNat 1545, Int.ofNat 769, Int.negSucc 713, Int.ofNat 805, Int.negSucc 184,
    Int.negSucc 4, Int.ofNat 38, Int.negSucc 59, Int.ofNat 19, Int.negSucc 14, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3214561152020, Int.negSucc 6224450527385, Int.ofNat 5425080074004, Int.negSucc 3907861841445, Int.ofNat 2194225000623, Int.negSucc 1162440906096, Int.ofNat 1160916375329, Int.negSucc 1678229345620,
    Int.ofNat 1944281174198, Int.negSucc 1656487094906, Int.ofNat 1058478497047, Int.negSucc 517513277783, Int.ofNat 196367632670, Int.negSucc 58055321948, Int.ofNat 12634667872, Int.negSucc 1373949331,
    Int.negSucc 188023568, Int.ofNat 924626, Int.ofNat 122526665, Int.negSucc 90528871, Int.negSucc 34866624, Int.ofNat 116225824, Int.negSucc 44022536, Int.negSucc 65732988,
    Int.ofNat 67402170, Int.ofNat 3000395, Int.negSucc 41522624, Int.ofNat 24985161, Int.ofNat 8352284, Int.negSucc 22479181, Int.ofNat 8708351, Int.ofNat 11213099,
    Int.negSucc 11350235, Int.negSucc 3295362, Int.ofNat 8300363, Int.ofNat 211170, Int.negSucc 4906821, Int.ofNat 267121, Int.ofNat 2643039, Int.negSucc 24102,
    Int.negSucc 1364338, Int.negSucc 171838, Int.ofNat 691222, Int.ofNat 203014, Int.negSucc 356437, Int.negSucc 146249, Int.ofNat 200123, Int.ofNat 73622,
    Int.negSucc 128781, Int.negSucc 15365, Int.ofNat 86358, Int.negSucc 16980, Int.negSucc 48222, Int.ofNat 22043, Int.ofNat 14837, Int.negSucc 11981,
    Int.ofNat 4139, Int.ofNat 1832, Int.negSucc 5627, Int.ofNat 1584, Int.ofNat 579, Int.negSucc 569, Int.ofNat 746, Int.negSucc 184,
    Int.ofNat 4, Int.ofNat 29, Int.negSucc 54, Int.ofNat 18, Int.negSucc 13, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 319049211464, Int.negSucc 1072719180129, Int.ofNat 2120266051580, Int.negSucc 3215009815170, Int.ofNat 3869687696481, Int.negSucc 3886321015918, Int.ofNat 3324828494750, Int.negSucc 2405649496754,
    Int.ofNat 1430252149132, Int.negSucc 668410613735, Int.ofNat 233935969028, Int.negSucc 63738022946, Int.ofNat 21979439018, Int.negSucc 12645024847, Int.ofNat 5618380585, Int.negSucc 1073091501,
    Int.negSucc 102736468, Int.ofNat 12440919, Int.ofNat 110149706, Int.negSucc 105738590, Int.negSucc 18746602, Int.ofNat 115670248, Int.negSucc 52132081, Int.negSucc 56824772,
    Int.ofNat 62547359, Int.ofNat 540786, Int.negSucc 34197147, Int.ofNat 20480507, Int.ofNat 5518905, Int.negSucc 16988248, Int.ofNat 7659773, Int.ofNat 7664443,
    Int.negSucc 8984934, Int.negSucc 1460037, Int.ofNat 6162997, Int.negSucc 805632, Int.negSucc 3465821, Int.ofNat 961681, Int.ofNat 1837255, Int.negSucc 540955,
    Int.negSucc 976706, Int.ofNat 198416, Int.ofNat 523924, Int.negSucc 46976, Int.negSucc 282078, Int.ofNat 15908, Int.ofNat 153524, Int.negSucc 26771,
    Int.negSucc 84711, Int.ofNat 37742, Int.ofNat 43976, Int.negSucc 32984, Int.negSucc 17989, Int.ofNat 16078, Int.ofNat 3172, Int.negSucc 2036,
    Int.ofNat 2868, Int.negSucc 1851, Int.negSucc 2472, Int.ofNat 714, Int.ofNat 171, Int.ofNat 72, Int.ofNat 350, Int.negSucc 61,
    Int.ofNat 4, Int.negSucc 4, Int.negSucc 27, Int.ofNat 3, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4888804605663, Int.ofNat 9093178646049, Int.negSucc 6915051072750, Int.ofNat 3303112985809, Int.ofNat 842875959253, Int.negSucc 3971997918695, Int.ofNat 4947939726504, Int.negSucc 3904129280277,
    Int.ofNat 2010446549742, Int.negSucc 471285756926, Int.negSucc 230701511527, Int.ofNat 305513257884, Int.negSucc 164435528689, Int.ofNat 51690189426, Int.negSucc 9065460882, Int.ofNat 866913909,
    Int.negSucc 220879730, Int.ofNat 45812642, Int.ofNat 93447929, Int.negSucc 119718487, Int.ofNat 3644627, Int.ofNat 111129772, Int.negSucc 63977807, Int.negSucc 46222376,
    Int.ofNat 61098403, Int.negSucc 3522202, Int.negSucc 29309857, Int.ofNat 18252993, Int.ofNat 3191458, Int.negSucc 13275094, Int.ofNat 7351955, Int.ofNat 4889638,
    Int.negSucc 7565683, Int.ofNat 217497, Int.ofNat 4708158, Int.negSucc 1829655, Int.negSucc 2420973, Int.ofNat 1645592, Int.ofNat 1242752, Int.negSucc 1017153,
    Int.negSucc 699149, Int.ofNat 523053, Int.ofNat 414714, Int.negSucc 261073, Int.negSucc 240151, Int.ofNat 155055, Int.ofNat 126516, Int.negSucc 114856,
    Int.negSucc 53317, Int.ofNat 86140, Int.ofNat 9728, Int.negSucc 48990, Int.ofNat 7854, Int.ofNat 12051, Int.negSucc 7032, Int.ofNat 6143,
    Int.ofNat 1859, Int.negSucc 4926, Int.ofNat 134, Int.ofNat 30, Int.negSucc 148, Int.ofNat 579, Int.ofNat 34, Int.ofNat 32,
    Int.ofNat 4, Int.negSucc 30, Int.negSucc 5, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 6172526265614, Int.ofNat 12169095776800, Int.negSucc 11223763490737, Int.ofNat 8760987585199, Int.negSucc 4717013160283, Int.ofNat 197949542239, Int.ofNat 3138380224644, Int.negSucc 4280142071975,
    Int.ofNat 3512907664006, Int.negSucc 1982629471235, Int.ofNat 728038967341, Int.negSucc 111471668314, Int.negSucc 45366195258, Int.ofNat 33575306678, Int.negSucc 9090632265, Int.ofNat 1252588183,
    Int.negSucc 286848173, Int.ofNat 102933512, Int.ofNat 63676668, Int.negSucc 129281009, Int.ofNat 38457172, Int.ofNat 99152828, Int.negSucc 85269606, Int.negSucc 32401219,
    Int.ofNat 70423376, Int.negSucc 13667327, Int.negSucc 31630915, Int.ofNat 24447524, Int.ofNat 2016251, Int.negSucc 16039444, Int.ofNat 9492299, Int.ofNat 5674920,
    Int.negSucc 9411827, Int.negSucc 3747, Int.ofNat 5962574, Int.negSucc 1557905, Int.negSucc 3162336, Int.ofNat 1289887, Int.ofNat 1625978, Int.negSucc 683865,
    Int.negSucc 867960, Int.ofNat 266873, Int.ofNat 476030, Int.negSucc 81259, Int.negSucc 259862, Int.ofNat 31719, Int.ofNat 139926, Int.negSucc 32363,
    Int.negSucc 75279, Int.ofNat 38858, Int.ofNat 38584, Int.negSucc 33183, Int.negSucc 16359, Int.ofNat 16653, Int.ofNat 3643, Int.negSucc 2705,
    Int.ofNat 2323, Int.negSucc 1668, Int.negSucc 2450, Int.ofNat 856, Int.ofNat 237, Int.ofNat 17, Int.ofNat 355, Int.negSucc 82,
    Int.ofNat 1, Int.negSucc 2, Int.negSucc 28, Int.ofNat 5, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1653299267220, Int.ofNat 4051076183980, Int.negSucc 6067996444493, Int.ofNat 8377590308317, Int.negSucc 9175243807252, Int.ofNat 7087289260265, Int.negSucc 2684589261382, Int.negSucc 1724688479539,
    Int.ofNat 4031383197063, Int.negSucc 3897603824098, Int.ofNat 2493618099348, Int.negSucc 1129932857083, Int.ofNat 359832933693, Int.negSucc 77360911762, Int.ofNat 11106055213, Int.negSucc 1214957039,
    Int.negSucc 95488887, Int.ofNat 161779306, Int.ofNat 16645432, Int.negSucc 125791233, Int.ofNat 75253079, Int.ofNat 74105840, Int.negSucc 102886600, Int.negSucc 12552324,
    Int.ofNat 77105673, Int.negSucc 25996069, Int.negSucc 32595450, Int.ofNat 31541995, Int.negSucc 377017, Int.negSucc 18785231, Int.ofNat 12777758, Int.ofNat 5729476,
    Int.negSucc 12098034, Int.ofNat 700811, Int.ofNat 7770504, Int.negSucc 2014093, Int.negSucc 4293250, Int.ofNat 1367745, Int.ofNat 2303733, Int.negSucc 563100,
    Int.negSucc 1254423, Int.ofNat 101028, Int.ofNat 688694, Int.ofNat 61125, Int.negSucc 379436, Int.negSucc 70116, Int.ofNat 215213, Int.ofNat 30242,
    Int.negSucc 130733, Int.ofNat 11309, Int.ofNat 79915, Int.negSucc 32636, Int.negSucc 40461, Int.ofNat 28696, Int.ofNat 10622, Int.negSucc 12840,
    Int.ofNat 4921, Int.ofNat 810, Int.negSucc 5320, Int.ofNat 2167, Int.ofNat 405, Int.negSucc 551, Int.ofNat 744, Int.negSucc 251,
    Int.ofNat 20, Int.ofNat 23, Int.negSucc 53, Int.ofNat 21, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc4_p1 : List (List Int) := [
  [
    Int.ofNat 5582401229938, Int.negSucc 9901364767613, Int.ofNat 5720932158847, Int.ofNat 1123028235180, Int.negSucc 7909551877208, Int.ofNat 10763217098702, Int.negSucc 8186569439918, Int.ofNat 2545946862769,
    Int.ofNat 2240780853977, Int.negSucc 4011087618512, Int.ofNat 3295836604924, Int.negSucc 1799848666165, Int.ofNat 692683543893, Int.negSucc 187083143256, Int.ofNat 34872752931, Int.negSucc 4590788055,
    Int.ofNat 303417621, Int.ofNat 163417991, Int.negSucc 47294472, Int.negSucc 105557358, Int.ofNat 107916707, Int.ofNat 38327262, Int.negSucc 108088168, Int.ofNat 14574867,
    Int.ofNat 67092315, Int.negSucc 35596310, Int.negSucc 22237279, Int.ofNat 29737235, Int.negSucc 5200349, Int.negSucc 13790686, Int.ofNat 13165464, Int.ofNat 1756249,
    Int.negSucc 10714194, Int.ofNat 2883154, Int.ofNat 6319157, Int.negSucc 2996227, Int.negSucc 3340748, Int.ofNat 1797742, Int.ofNat 1817218, Int.negSucc 782935,
    Int.negSucc 1047540, Int.ofNat 232257, Int.ofNat 612159, Int.negSucc 19082, Int.negSucc 351425, Int.negSucc 23851, Int.ofNat 201192, Int.ofNat 5618,
    Int.negSucc 120135, Int.ofNat 23354, Int.ofNat 71322, Int.negSucc 37766, Int.negSucc 34790, Int.ofNat 30145, Int.ofNat 8103, Int.negSucc 12524,
    Int.ofNat 5323, Int.ofNat 145, Int.negSucc 5016, Int.ofNat 2390, Int.ofNat 247, Int.negSucc 489, Int.ofNat 725, Int.negSucc 277,
    Int.ofNat 34, Int.ofNat 16, Int.negSucc 50, Int.ofNat 21, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 9026470622982, Int.negSucc 17104700432843, Int.ofNat 13397895118824, Int.negSucc 6160583674465, Int.negSucc 2567759115482, Int.ofNat 8549335516535, Int.negSucc 9029781621612, Int.ofNat 5153039547355,
    Int.negSucc 513187643415, Int.negSucc 2116158534979, Int.ofNat 2393649795994, Int.negSucc 1525350943661, Int.ofNat 660511046400, Int.negSucc 199336464338, Int.ofNat 41191806417, Int.negSucc 5807577338,
    Int.ofNat 572986959, Int.ofNat 81231301, Int.negSucc 99196061, Int.negSucc 57870826, Int.ofNat 126640199, Int.negSucc 9339165, Int.negSucc 94820355, Int.ofNat 45302411,
    Int.ofNat 37866756, Int.negSucc 38324418, Int.negSucc 1152367, Int.ofNat 17162873, Int.negSucc 11073615, Int.negSucc 1145703, Int.ofNat 9935012, Int.negSucc 5660952,
    Int.negSucc 5170434, Int.ofNat 6243765, Int.ofNat 1722170, Int.negSucc 4504265, Int.negSucc 410891, Int.ofNat 2687217, Int.ofNat 240884, Int.negSucc 1445678,
    Int.negSucc 306710, Int.ofNat 732576, Int.ofNat 297095, Int.negSucc 371632, Int.negSucc 216410, Int.ofNat 210313, Int.ofNat 123884, Int.negSucc 141212,
    Int.negSucc 51706, Int.ofNat 101729, Int.ofNat 6451, Int.negSucc 61835, Int.ofNat 11714, Int.ofNat 21727, Int.negSucc 10192, Int.ofNat 2115,
    Int.ofNat 3669, Int.negSucc 5419, Int.negSucc 243, Int.ofNat 1172, Int.negSucc 421, Int.ofNat 465, Int.ofNat 137, Int.negSucc 104,
    Int.ofNat 41, Int.negSucc 35, Int.negSucc 8, Int.ofNat 0, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 6852224088610, Int.negSucc 13423058536364, Int.ofNat 11737660986188, Int.negSucc 7481898642770, Int.ofNat 1395119496325, Int.ofNat 3806885829078, Int.negSucc 5749409145022, Int.ofNat 4409081400928,
    Int.negSucc 1740343949997, Int.negSucc 273202988561, Int.ofNat 959742765234, Int.negSucc 772098958006, Int.ofNat 383010922223, Int.negSucc 129139864534, Int.ofNat 29313302795, Int.negSucc 4307204734,
    Int.ofNat 502942897, Int.negSucc 32513308, Int.negSucc 107398625, Int.ofNat 6172260, Int.ofNat 124299448, Int.negSucc 58854294, Int.negSucc 69409678, Int.ofNat 69622446,
    Int.ofNat 6257186, Int.negSucc 36031421, Int.ofNat 16981247, Int.ofNat 3894579, Int.negSucc 13609234, Int.ofNat 9660549, Int.ofNat 4784948, Int.negSucc 10531541,
    Int.ofNat 1070793, Int.ofNat 7227713, Int.negSucc 3025849, Int.negSucc 4166524, Int.ofNat 2594095, Int.ofNat 2334983, Int.negSucc 1485071, Int.negSucc 1362946,
    Int.ofNat 628689, Int.ofNat 815755, Int.negSucc 198864, Int.negSucc 490008, Int.ofNat 54427, Int.ofNat 299117, Int.negSucc 36018, Int.negSucc 185869,
    Int.ofNat 49538, Int.ofNat 108942, Int.negSucc 54007, Int.negSucc 47742, Int.ofNat 38348, Int.ofNat 4516, Int.negSucc 14008, Int.ofNat 11692,
    Int.negSucc 940, Int.negSucc 6900, Int.ofNat 2797, Int.negSucc 190, Int.negSucc 416, Int.ofNat 938, Int.negSucc 275, Int.ofNat 56,
    Int.ofNat 15, Int.negSucc 58, Int.ofNat 18, Int.negSucc 15, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2933552101687, Int.negSucc 5857968698306, Int.ofNat 5297757829934, Int.negSucc 3391810900662, Int.ofNat 419310869025, Int.ofNat 2175328692697, Int.negSucc 3084141103202, Int.ofNat 2281787594332,
    Int.negSucc 824284029083, Int.negSucc 233384994557, Int.ofNat 563046016761, Int.negSucc 435063255422, Int.ofNat 214780432915, Int.negSucc 74166898061, Int.ofNat 17614278422, Int.negSucc 2474392872,
    Int.ofNat 196802757, Int.negSucc 97046922, Int.negSucc 63872704, Int.ofNat 71465137, Int.ofNat 95668441, Int.negSucc 105573193, Int.negSucc 33609701, Int.ofNat 83523585,
    Int.negSucc 18770630, Int.negSucc 31696967, Int.ofNat 25663324, Int.negSucc 2625639, Int.negSucc 12804066, Int.ofNat 12715911, Int.ofNat 1589904, Int.negSucc 10489904,
    Int.ofNat 3488757, Int.ofNat 5755734, Int.negSucc 4269505, Int.negSucc 2525467, Int.ofNat 3160335, Int.ofNat 1095461, Int.negSucc 1787792, Int.negSucc 598077,
    Int.ofNat 833060, Int.ofNat 392259, Int.negSucc 343687, Int.negSucc 258281, Int.ofNat 147363, Int.ofNat 162190, Int.negSucc 84179, Int.negSucc 98462,
    Int.ofNat 63342, Int.ofNat 55688, Int.negSucc 46428, Int.negSucc 23786, Int.ofNat 24490, Int.ofNat 1552, Int.negSucc 5389, Int.ofNat 7163,
    Int.negSucc 2449, Int.negSucc 4316, Int.ofNat 1783, Int.negSucc 120, Int.negSucc 43, Int.ofNat 627, Int.negSucc 182, Int.ofNat 40,
    Int.negSucc 3, Int.negSucc 41, Int.ofNat 11, Int.negSucc 11, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1930777098840, Int.negSucc 3583326029477, Int.ofNat 2379154329673, Int.ofNat 95102713920, Int.negSucc 3025400009677, Int.ofNat 4728670583529, Int.negSucc 4207259983080, Int.ofNat 2099144635208,
    Int.ofNat 30467696821, Int.negSucc 1098163056764, Int.ofNat 1106646984959, Int.negSucc 665882679561, Int.ofNat 277863614731, Int.negSucc 83565165265, Int.ofNat 18220446812, Int.negSucc 2438060679,
    Int.negSucc 35963484, Int.negSucc 50216581, Int.ofNat 9331143, Int.ofNat 106584541, Int.ofNat 33231282, Int.negSucc 130928059, Int.ofNat 17357775, Int.ofNat 80790399,
    Int.negSucc 42162378, Int.negSucc 22188195, Int.ofNat 29773056, Int.negSucc 7274681, Int.negSucc 10511559, Int.ofNat 13029017, Int.negSucc 886113, Int.negSucc 8924209,
    Int.ofNat 4661350, Int.ofNat 3677755, Int.negSucc 4456220, Int.negSucc 630080, Int.ofNat 3009319, Int.negSucc 306876, Int.negSucc 1676035, Int.ofNat 298690,
    Int.ofNat 831790, Int.negSucc 134718, Int.negSucc 399618, Int.ofNat 48744, Int.ofNat 205168, Int.negSucc 28394, Int.negSucc 115850, Int.ofNat 27327,
    Int.ofNat 62460, Int.negSucc 21852, Int.negSucc 22143, Int.ofNat 9478, Int.negSucc 3415, Int.ofNat 803, Int.ofNat 9382, Int.negSucc 2669,
    Int.negSucc 3338, Int.ofNat 330, Int.negSucc 979, Int.ofNat 493, Int.ofNat 528, Int.negSucc 50, Int.ofNat 141, Int.negSucc 57,
    Int.negSucc 17, Int.negSucc 6, Int.negSucc 12, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3360855424129, Int.negSucc 6248705567157, Int.ofNat 4437062650322, Int.negSucc 943089525209, Int.negSucc 3254564905001, Int.ofNat 6100592003197, Int.negSucc 6189517931571, Int.ofNat 3998899687389,
    Int.negSucc 1301744924158, Int.negSucc 419758405956, Int.ofNat 876039952882, Int.negSucc 628233400968, Int.ofNat 283153480072, Int.negSucc 87424194095, Int.ofNat 19238854940, Int.negSucc 2907638632,
    Int.negSucc 26856651, Int.ofNat 64766801, Int.ofNat 52097922, Int.ofNat 92923619, Int.negSucc 42830018, Int.negSucc 117554419, Int.ofNat 76256944, Int.ofNat 58085863,
    Int.negSucc 70097149, Int.negSucc 2815193, Int.ofNat 36967929, Int.negSucc 18502104, Int.negSucc 8444205, Int.ofNat 17294370, Int.negSucc 5014215, Int.negSucc 9160708,
    Int.ofNat 7655875, Int.ofNat 2487243, Int.negSucc 5886080, Int.ofNat 548713, Int.ofNat 3515637, Int.negSucc 1052872, Int.negSucc 1835318, Int.ofNat 674445,
    Int.ofNat 895775, Int.negSucc 299440, Int.negSucc 434328, Int.ofNat 118136, Int.ofNat 221611, Int.negSucc 59420, Int.negSucc 120003, Int.ofNat 40875,
    Int.ofNat 62871, Int.negSucc 26032, Int.negSucc 24300, Int.ofNat 9357, Int.ofNat 624, Int.ofNat 1320, Int.ofNat 6362, Int.negSucc 1987,
    Int.negSucc 3039, Int.negSucc 367, Int.negSucc 180, Int.ofNat 420, Int.ofNat 338, Int.ofNat 101, Int.ofNat 22, Int.negSucc 30,
    Int.negSucc 12, Int.negSucc 16, Int.negSucc 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2789848351464, Int.negSucc 5570708477378, Int.ofNat 5298467669161, Int.negSucc 4214594100898, Int.ofNat 1991996055861, Int.ofNat 937346614335, Int.negSucc 3434772722512, Int.ofNat 4455068275637,
    Int.negSucc 3865517187562, Int.ofNat 2442417729015, Int.negSucc 1125034500345, Int.ofNat 360629695744, Int.negSucc 71107197800, Int.ofNat 4935148557, Int.ofNat 1831445032, Int.negSucc 1009202241,
    Int.ofNat 70451939, Int.ofNat 127626049, Int.ofNat 38552722, Int.ofNat 44827995, Int.negSucc 103641349, Int.negSucc 57831275, Int.ofNat 119969040, Int.ofNat 10422968,
    Int.negSucc 87765273, Int.ofNat 26716714, Int.ofNat 39066255, Int.negSucc 34069861, Int.negSucc 3107593, Int.ofNat 22967633, Int.negSucc 11819331, Int.negSucc 9289295,
    Int.ofNat 12822972, Int.ofNat 932864, Int.negSucc 8997906, Int.ofNat 1770459, Int.ofNat 5246009, Int.negSucc 1545086, Int.negSucc 2807713, Int.ofNat 697530,
    Int.ofNat 1450040, Int.negSucc 145616, Int.negSucc 748469, Int.negSucc 51868, Int.ofNat 403474, Int.ofNat 69006, Int.negSucc 236943, Int.negSucc 35780,
    Int.ofNat 149874, Int.ofNat 3015, Int.negSucc 88303, Int.ofNat 14262, Int.ofNat 36498, Int.negSucc 16323, Int.negSucc 3061, Int.ofNat 10759,
    Int.negSucc 7252, Int.negSucc 3100, Int.ofNat 3899, Int.negSucc 1269, Int.ofNat 155, Int.ofNat 780, Int.negSucc 516, Int.ofNat 180,
    Int.negSucc 39, Int.negSucc 47, Int.ofNat 32, Int.negSucc 23, Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2823934445739, Int.ofNat 4778553282559, Int.negSucc 1771262122937, Int.negSucc 3233741904182, Int.ofNat 7885033294204, Int.negSucc 8924521512138, Int.ofNat 5432303485641, Int.ofNat 66082264043,
    Int.negSucc 4019852345114, Int.ofNat 4865231956447, Int.negSucc 3543317783356, Int.ofNat 1809563238835, Int.negSucc 669337062211, Int.ofNat 179590889775, Int.negSucc 34415997906, Int.ofNat 4043828999,
    Int.negSucc 33454943, Int.ofNat 73954274, Int.negSucc 8726089, Int.negSucc 13126625, Int.negSucc 112434064, Int.ofNat 32972115, Int.ofNat 109321183, Int.negSucc 50716736,
    Int.negSucc 63715101, Int.ofNat 49825027, Int.ofNat 19225079, Int.negSucc 35166226, Int.ofNat 7758034, Int.ofNat 16282857, Int.negSucc 15714437, Int.negSucc 2185272,
    Int.ofNat 12876192, Int.negSucc 4016600, Int.negSucc 7796583, Int.ofNat 4524226, Int.ofNat 4225461, Int.negSucc 2891499, Int.negSucc 2321524, Int.ofNat 1325863,
    Int.ofNat 1331272, Int.negSucc 441269, Int.negSucc 775935, Int.ofNat 93622, Int.ofNat 454612, Int.negSucc 8531, Int.negSucc 272570, Int.ofNat 9261,
    Int.ofNat 168907, Int.negSucc 24886, Int.negSucc 97225, Int.ofNat 31146, Int.ofNat 39416, Int.negSucc 24925, Int.negSucc 2015, Int.ofNat 13535,
    Int.negSucc 9841, Int.negSucc 2655, Int.ofNat 5227, Int.negSucc 2206, Int.ofNat 341, Int.ofNat 919, Int.negSucc 746, Int.ofNat 304,
    Int.negSucc 76, Int.negSucc 47, Int.ofNat 44, Int.negSucc 31, Int.ofNat 14, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc4_p2 : List (List Int) := [
  [
    Int.negSucc 8329278752287, Int.ofNat 15412966912028, Int.negSucc 10685614373542, Int.ofNat 1802696199994, Int.ofNat 8279686843874, Int.negSucc 14104499443357, Int.ofNat 12630425189449, Int.negSucc 6062606078620,
    Int.negSucc 547403725169, Int.ofNat 3776812916334, Int.negSucc 3671678224113, Int.ofNat 2182189021871, Int.negSucc 899277962050, Int.ofNat 262906798610, Int.negSucc 54477542859, Int.ofNat 7503565062,
    Int.negSucc 228971059, Int.negSucc 49917329, Int.negSucc 45914392, Int.negSucc 46118012, Int.negSucc 62014296, Int.ofNat 105266353, Int.ofNat 37298244, Int.negSucc 92589994,
    Int.ofNat 5836405, Int.ofNat 47134910, Int.negSucc 21467109, Int.negSucc 11007578, Int.ofNat 18402048, Int.negSucc 6025314, Int.negSucc 10161723, Int.ofNat 10401212,
    Int.ofNat 3182119, Int.negSucc 9007977, Int.ofNat 334317, Int.ofNat 5994831, Int.negSucc 988813, Int.negSucc 3364394, Int.ofNat 501595, Int.ofNat 1677832,
    Int.negSucc 26601, Int.negSucc 782849, Int.negSucc 161212, Int.ofNat 371168, Int.ofNat 168939, Int.negSucc 198881, Int.negSucc 121291, Int.ofNat 123992,
    Int.ofNat 72882, Int.negSucc 81077, Int.negSucc 32156, Int.ofNat 44714, Int.ofNat 1951, Int.negSucc 15071, Int.ofNat 10947, Int.ofNat 225,
    Int.negSucc 8114, Int.ofNat 2493, Int.ofNat 1312, Int.negSucc 1170, Int.ofNat 959, Int.negSucc 3, Int.negSucc 245, Int.ofNat 156,
    Int.negSucc 93, Int.ofNat 7, Int.ofNat 5, Int.negSucc 10, Int.ofNat 5, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 9678463644734, Int.ofNat 18705823092937, Int.negSucc 15607650816970, Int.ofNat 8554792945661, Int.ofNat 1138207925087, Int.negSucc 9237677876063, Int.ofNat 12026088706836, Int.negSucc 9413142654137,
    Int.ofNat 4506303433840, Int.negSucc 615230840640, Int.negSucc 1003311665734, Int.ofNat 1006396520004, Int.negSucc 525446446853, Int.ofNat 178724973342, Int.negSucc 41541927673, Int.ofNat 6701763159,
    Int.negSucc 408628767, Int.negSucc 147316964, Int.negSucc 31823330, Int.negSucc 41268616, Int.ofNat 15759886, Int.ofNat 114877455, Int.negSucc 59610499, Int.negSucc 80995791,
    Int.ofNat 80871077, Int.ofNat 11595410, Int.negSucc 54457170, Int.ofNat 26910963, Int.ofNat 18032954, Int.negSucc 29807217, Int.ofNat 3750924, Int.ofNat 19298749,
    Int.negSucc 11199477, Int.negSucc 9753468, Int.ofNat 10769629, Int.ofNat 4496488, Int.negSucc 7419482, Int.negSucc 2271470, Int.ofNat 4088303, Int.ofNat 1389315,
    Int.negSucc 1900030, Int.negSucc 942961, Int.ofNat 794485, Int.ofNat 641136, Int.negSucc 338305, Int.negSucc 421450, Int.ofNat 178530, Int.ofNat 258659,
    Int.negSucc 125562, Int.negSucc 130153, Int.ofNat 95041, Int.ofNat 32800, Int.negSucc 59374, Int.ofNat 18906, Int.ofNat 22805, Int.negSucc 23761,
    Int.ofNat 832, Int.ofNat 7649, Int.negSucc 5532, Int.ofNat 1883, Int.ofNat 1114, Int.negSucc 1263, Int.ofNat 668, Int.negSucc 214,
    Int.negSucc 45, Int.ofNat 69, Int.negSucc 55, Int.ofNat 26, Int.negSucc 11, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 512764979220, Int.ofNat 1623191734621, Int.negSucc 3363483873300, Int.ofNat 5563250627935, Int.negSucc 6529341878901, Int.ofNat 4775304042721, Int.negSucc 747397538345, Int.negSucc 3258156712724,
    Int.ofNat 5118084763335, Int.negSucc 4553449954097, Int.ofNat 2825481104332, Int.negSucc 1275842846266, Int.ofNat 419335768542, Int.negSucc 98985462865, Int.ofNat 16253037274, Int.negSucc 1339955500,
    Int.negSucc 83605540, Int.negSucc 99386619, Int.ofNat 20028805, Int.negSucc 19258912, Int.ofNat 63646637, Int.ofNat 51881699, Int.negSucc 107070895, Int.negSucc 16271996,
    Int.ofNat 96326600, Int.negSucc 30374974, Int.negSucc 46874120, Int.ofNat 44106462, Int.ofNat 3480228, Int.negSucc 30722562, Int.ofNat 15639991, Int.ofNat 12551569,
    Int.negSucc 18058975, Int.negSucc 1326497, Int.ofNat 14062657, Int.negSucc 2376825, Int.negSucc 9111650, Int.ofNat 2152916, Int.ofNat 5235349, Int.negSucc 1036209,
    Int.negSucc 2790009, Int.ofNat 266052, Int.ofNat 1457130, Int.ofNat 38230, Int.negSucc 785354, Int.negSucc 82680, Int.ofNat 441345, Int.ofNat 37946,
    Int.negSucc 245298, Int.ofNat 17497, Int.ofNat 116078, Int.negSucc 48339, Int.negSucc 33813, Int.ofNat 44432, Int.negSucc 3070, Int.negSucc 21398,
    Int.ofNat 9853, Int.ofNat 1997, Int.negSucc 4897, Int.ofNat 3381, Int.negSucc 154, Int.negSucc 925, Int.ofNat 766, Int.negSucc 379,
    Int.ofNat 52, Int.ofNat 42, Int.negSucc 55, Int.ofNat 33, Int.negSucc 16, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5323127219385, Int.negSucc 9594544779727, Int.ofNat 5810686989308, Int.ofNat 894587719729, Int.negSucc 7956976393004, Int.ofNat 11232271777226, Int.negSucc 8851224900083, Int.ofNat 3070533874824,
    Int.ofNat 2013477740574, Int.negSucc 4014773701838, Int.ofNat 3385241530160, Int.negSucc 1880065149112, Int.ofNat 739286258446, Int.negSucc 207920543615, Int.ofNat 41502860149, Int.negSucc 5406651636,
    Int.ofNat 134436986, Int.ofNat 2517435, Int.ofNat 45709706, Int.ofNat 1802114, Int.ofNat 67207880, Int.negSucc 33457598, Int.negSucc 78720233, Int.ofNat 56439599,
    Int.ofNat 38290502, Int.negSucc 48648997, Int.negSucc 195003, Int.ofNat 25464255, Int.negSucc 14884369, Int.negSucc 6143164, Int.ofNat 14248335, Int.negSucc 4175128,
    Int.negSucc 9245263, Int.ofNat 7436048, Int.ofNat 5131578, Int.negSucc 6575212, Int.negSucc 2747589, Int.ofNat 4277240, Int.ofNat 1535347, Int.negSucc 2257181,
    Int.negSucc 913908, Int.ofNat 1031539, Int.ofNat 568025, Int.negSucc 442520, Int.negSucc 353734, Int.ofNat 198032, Int.ofNat 208573, Int.negSucc 101838,
    Int.negSucc 105725, Int.ofNat 63670, Int.ofNat 33076, Int.negSucc 43302, Int.ofNat 6753, Int.ofNat 24318, Int.negSucc 14475, Int.negSucc 7170,
    Int.ofNat 7274, Int.negSucc 1807, Int.negSucc 1053, Int.ofNat 2103, Int.negSucc 713, Int.negSucc 127, Int.ofNat 288, Int.negSucc 233,
    Int.ofNat 70, Int.negSucc 7, Int.negSucc 16, Int.ofNat 14, Int.negSucc 8, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 10512272644938, Int.negSucc 20187268351121, Int.ofNat 16387124090413, Int.negSucc 8077423232580, Int.negSucc 2851277629699, Int.ofNat 11292339220609, Int.negSucc 13245032527150, Int.ofNat 9256132188578,
    Int.negSucc 3361062241324, Int.negSucc 716780914791, Int.ofNat 1965090215733, Int.negSucc 1498775827817, Int.ofNat 709701947326, Int.negSucc 229107447219, Int.ofNat 51332780356, Int.negSucc 7883429113,
    Int.ofNat 482942049, Int.ofNat 113081039, Int.ofNat 37330635, Int.ofNat 14431704, Int.ofNat 15809741, Int.negSucc 84166536, Int.ofNat 8988112, Int.ofNat 76286178,
    Int.negSucc 43676187, Int.negSucc 23055612, Int.ofNat 39957677, Int.negSucc 13865023, Int.negSucc 17753241, Int.ofNat 21302891, Int.ofNat 1273286, Int.negSucc 16536132,
    Int.ofNat 5412685, Int.ofNat 11138905, Int.negSucc 6097046, Int.negSucc 7246304, Int.ofNat 4341509, Int.ofNat 4492583, Int.negSucc 2318442, Int.negSucc 2640452,
    Int.ofNat 939561, Int.ofNat 1511916, Int.negSucc 254877, Int.negSucc 878774, Int.ofNat 12943, Int.ofNat 530916, Int.ofNat 13612, Int.negSucc 322967,
    Int.ofNat 36753, Int.ofNat 176341, Int.negSucc 83709, Int.negSucc 65257, Int.ofNat 83163, Int.negSucc 2619, Int.negSucc 41081, Int.ofNat 21289,
    Int.ofNat 2170, Int.negSucc 10129, Int.ofNat 7127, Int.negSucc 829, Int.negSucc 1544, Int.ofNat 1457, Int.negSucc 730, Int.ofNat 127,
    Int.ofNat 62, Int.negSucc 88, Int.ofNat 53, Int.negSucc 25, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1553186046634, Int.negSucc 3509716458386, Int.ofNat 4533142984826, Int.negSucc 5459839290120, Int.ofNat 5146650645834, Int.negSucc 2947558570057, Int.negSucc 395653248936, Int.ofNat 3162387935103,
    Int.negSucc 4101014361511, Int.ofNat 3342166937497, Int.negSucc 1940956189301, Int.ofNat 819912416605, Int.negSucc 248070988675, Int.ofNat 52016316937, Int.negSucc 7032564295, Int.ofNat 221513438,
    Int.ofNat 111542104, Int.ofNat 81450303, Int.negSucc 16100435, Int.ofNat 3710479, Int.negSucc 21158223, Int.negSucc 54141051, Int.ofNat 66633602, Int.ofNat 32912144,
    Int.negSucc 76845992, Int.ofNat 16212161, Int.ofNat 41970401, Int.negSucc 35993875, Int.negSucc 4659468, Int.ofNat 26471474, Int.negSucc 12647412, Int.negSucc 11293753,
    Int.ofNat 15278009, Int.ofNat 2196100, Int.negSucc 12332957, Int.ofNat 941164, Int.ofNat 8369379, Int.negSucc 1187961, Int.negSucc 5062255, Int.ofNat 660805,
    Int.ofNat 2835898, Int.negSucc 212739, Int.negSucc 1541687, Int.ofNat 18040, Int.ofNat 847302, Int.negSucc 5168, Int.negSucc 470881, Int.ofNat 61754,
    Int.ofNat 248079, Int.negSucc 106887, Int.negSucc 103197, Int.ofNat 99102, Int.ofNat 17055, Int.negSucc 51018, Int.ofNat 14417, Int.ofNat 9478,
    Int.negSucc 11978, Int.ofNat 4005, Int.ofNat 2657, Int.negSucc 2533, Int.ofNat 931, Int.ofNat 134, Int.negSucc 437, Int.ofNat 245,
    Int.negSucc 83, Int.negSucc 7, Int.ofNat 24, Int.negSucc 18, Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4885173615185, Int.ofNat 9053272912198, Int.negSucc 6320863230601, Int.ofNat 1186233820842, Int.ofNat 4602428088725, Int.negSucc 7860903116379, Int.ofNat 6874138713438, Int.negSucc 3010561599411,
    Int.negSucc 757036897457, Int.ofNat 2486287722003, Int.negSucc 2283402340763, Int.ofNat 1327424557426, Int.negSucc 540710745011, Int.ofNat 156948314445, Int.negSucc 32255842757, Int.ofNat 4406248936,
    Int.negSucc 188264950, Int.negSucc 3907701, Int.negSucc 44204389, Int.ofNat 11804626, Int.negSucc 33347628, Int.ofNat 5216391, Int.ofNat 55778312, Int.negSucc 31177052,
    Int.negSucc 29962675, Int.ofNat 33314109, Int.ofNat 62288, Int.negSucc 17340251, Int.ofNat 10884826, Int.ofNat 2611506, Int.negSucc 9251035, Int.ofNat 4006678,
    Int.ofNat 5550688, Int.negSucc 5168801, Int.negSucc 3153488, Int.ofNat 4233233, Int.ofNat 1771988, Int.negSucc 2871023, Int.negSucc 937304, Int.ofNat 1709760,
    Int.ofNat 465636, Int.negSucc 920906, Int.negSucc 220630, Int.ofNat 466481, Int.ofNat 85227, Int.negSucc 230717, Int.negSucc 6182, Int.ofNat 113120,
    Int.negSucc 27962, Int.negSucc 54766, Int.ofNat 27210, Int.ofNat 23428, Int.negSucc 11832, Int.negSucc 6072, Int.ofNat 2033, Int.negSucc 485,
    Int.negSucc 909, Int.ofNat 1160, Int.ofNat 725, Int.negSucc 589, Int.ofNat 177, Int.ofNat 53, Int.negSucc 175, Int.ofNat 92,
    Int.negSucc 36, Int.negSucc 1, Int.ofNat 10, Int.negSucc 8, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3894278478521, Int.ofNat 7478915446743, Int.negSucc 6040771941186, Int.ofNat 2835804274934, Int.ofNat 1458977829736, Int.negSucc 4873260620031, Int.ofNat 5775793756724, Int.negSucc 4265423511391,
    Int.ofNat 1866451114237, Int.negSucc 87132512234, Int.negSucc 580038051746, Int.ofNat 512763771490, Int.negSucc 256266872044, Int.ofNat 85080830615, Int.negSucc 19402965725, Int.ofNat 3024699845,
    Int.negSucc 174567175, Int.negSucc 53644106, Int.negSucc 17983513, Int.ofNat 1759985, Int.negSucc 17698052, Int.ofNat 42994169, Int.ofNat 3011933, Int.negSucc 47986917,
    Int.ofNat 26069625, Int.ofNat 17274690, Int.negSucc 29042421, Int.ofNat 8778564, Int.ofNat 14023870, Int.negSucc 15354865, Int.negSucc 1148952, Int.ofNat 11879642,
    Int.negSucc 3717761, Int.negSucc 7405913, Int.ofNat 3786503, Int.ofNat 4393472, Int.negSucc 2492811, Int.negSucc 2566986, Int.ofNat 1299825, Int.ofNat 1463888,
    Int.negSucc 535141, Int.negSucc 812880, Int.ofNat 144597, Int.ofNat 449281, Int.ofNat 3570, Int.negSucc 264834, Int.negSucc 20063, Int.ofNat 177692,
    Int.negSucc 16968, Int.negSucc 123637, Int.ofNat 52156, Int.ofNat 65815, Int.negSucc 54702, Int.negSucc 9973, Int.ofNat 28690, Int.negSucc 15482,
    Int.negSucc 2409, Int.ofNat 9340, Int.negSucc 5073, Int.ofNat 583, Int.ofNat 1290, Int.negSucc 1271, Int.ofNat 570, Int.negSucc 126,
    Int.negSucc 55, Int.ofNat 72, Int.negSucc 46, Int.ofNat 22, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc4_p3 : List (List Int) := [
  [
    Int.negSucc 4686709124871, Int.ofNat 9314904189574, Int.negSucc 8583817863373, Int.ofNat 6268512616229, Int.negSucc 2459353167626, Int.negSucc 1412959588472, Int.ofNat 3675622427024, Int.negSucc 3755010565940,
    Int.ofNat 2428110735019, Int.negSucc 945328399232, Int.ofNat 63453100471, Int.ofNat 191982141461, Int.negSucc 145354577845, Int.ofNat 58745612488, Int.negSucc 15193165199, Int.ofNat 2702352170,
    Int.negSucc 258185019, Int.negSucc 66474251, Int.ofNat 4112844, Int.ofNat 724154, Int.ofNat 6103473, Int.ofNat 35935576, Int.negSucc 35835588, Int.negSucc 16891154,
    Int.ofNat 41310990, Int.negSucc 15576227, Int.negSucc 17953759, Int.ofNat 23931228, Int.negSucc 4215224, Int.negSucc 14195401, Int.ofNat 11559643, Int.ofNat 3898915,
    Int.negSucc 9595914, Int.ofNat 665496, Int.ofNat 5909891, Int.negSucc 1364128, Int.negSucc 3381213, Int.ofNat 854871, Int.ofNat 1988116, Int.negSucc 337057,
    Int.negSucc 1198340, Int.ofNat 58815, Int.ofNat 725324, Int.ofNat 28690, Int.negSucc 453431, Int.negSucc 10411, Int.ofNat 299116, Int.negSucc 41591,
    Int.negSucc 190316, Int.ofNat 75568, Int.ofNat 90513, Int.negSucc 68939, Int.negSucc 11951, Int.ofNat 34607, Int.negSucc 18515, Int.negSucc 4472,
    Int.ofNat 11072, Int.negSucc 4577, Int.negSucc 216, Int.ofNat 1694, Int.negSucc 1186, Int.ofNat 309, Int.ofNat 43, Int.negSucc 118,
    Int.ofNat 68, Int.negSucc 26, Int.ofNat 5, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6528483236486, Int.negSucc 12353769046727, Int.ofNat 9433945683638, Int.negSucc 3528814261866, Int.negSucc 3603434612564, Int.ofNat 8246850250847, Int.negSucc 8065992312771, Int.ofNat 4227868455283,
    Int.ofNat 1650325741, Int.negSucc 2231427996301, Int.ofNat 2310274105829, Int.negSucc 1420347318637, Int.ofNat 602606260206, Int.negSucc 181212590271, Int.ofNat 38446976298, Int.negSucc 5502866993,
    Int.ofNat 327958884, Int.ofNat 13902366, Int.ofNat 43288085, Int.negSucc 10121856, Int.ofNat 10764987, Int.ofNat 1819945, Int.negSucc 30480090, Int.ofNat 11928255,
    Int.ofNat 18531035, Int.negSucc 13514340, Int.negSucc 3092253, Int.ofNat 6345149, Int.negSucc 3743571, Int.ofNat 690719, Int.ofNat 3819485, Int.negSucc 3656132,
    Int.negSucc 2139039, Int.ofNat 3716537, Int.ofNat 1176647, Int.negSucc 2979132, Int.negSucc 923896, Int.ofNat 2272704, Int.ofNat 819578, Int.negSucc 1647451,
    Int.negSucc 644439, Int.ofNat 1113252, Int.ofNat 433018, Int.negSucc 731755, Int.negSucc 235770, Int.ofNat 489536, Int.ofNat 78974, Int.negSucc 318458,
    Int.ofNat 20649, Int.ofNat 173243, Int.negSucc 61438, Int.negSucc 55821, Int.ofNat 53157, Int.negSucc 6987, Int.negSucc 21870, Int.ofNat 15507,
    Int.ofNat 108, Int.negSucc 4650, Int.ofNat 3188, Int.negSucc 667, Int.negSucc 535, Int.ofNat 469, Int.negSucc 204, Int.ofNat 21,
    Int.ofNat 23, Int.negSucc 18, Int.ofNat 6, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1842515006782, Int.negSucc 3617347414198, Int.ofNat 3206437591822, Int.negSucc 2124915465909, Int.ofNat 458963870843, Int.ofNat 1166136473443, Int.negSucc 2044528319639, Int.ofNat 1952560074410,
    Int.negSucc 1253887525816, Int.ofNat 514754517514, Int.negSucc 73720238462, Int.negSucc 64956298331, Int.ofNat 55963434518, Int.negSucc 22965542888, Int.ofNat 5923374468, Int.negSucc 1028039645,
    Int.ofNat 55677113, Int.ofNat 38671716, Int.ofNat 10404058, Int.negSucc 17773938, Int.ofNat 25534781, Int.negSucc 27927034, Int.negSucc 7223901, Int.ofNat 34354857,
    Int.negSucc 17495740, Int.negSucc 12073094, Int.ofNat 18293400, Int.negSucc 5698042, Int.negSucc 7413142, Int.ofNat 9925056, Int.negSucc 921922, Int.negSucc 6380925,
    Int.ofNat 3830874, Int.ofNat 1910179, Int.negSucc 3753711, Int.ofNat 476327, Int.ofNat 2891472, Int.negSucc 1005226, Int.negSucc 2055625, Int.ofNat 788071,
    Int.ofNat 1391666, Int.negSucc 501834, Int.negSucc 907411, Int.ofNat 334825, Int.ofNat 562333, Int.negSucc 257068, Int.negSucc 302844, Int.ofNat 202411,
    Int.ofNat 107709, Int.negSucc 138406, Int.ofNat 10757, Int.ofNat 66945, Int.negSucc 43492, Int.negSucc 11725, Int.ofNat 23549, Int.negSucc 8517,
    Int.negSucc 2117, Int.ofNat 4884, Int.negSucc 2444, Int.ofNat 124, Int.ofNat 502, Int.negSucc 414, Int.ofNat 149, Int.negSucc 22,
    Int.negSucc 12, Int.ofNat 9, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 43075684924, Int.negSucc 308753893413, Int.ofNat 929231177399, Int.negSucc 1668311437564, Int.ofNat 1953586700261, Int.negSucc 1336869345557, Int.ofNat 16505635657, Int.ofNat 1241532964205,
    Int.negSucc 1772229022743, Int.ofNat 1523600869704, Int.negSucc 925430100159, Int.ofNat 409930183274, Int.negSucc 131519177712, Int.ofNat 29870268218, Int.negSucc 4601877715, Int.ofNat 336558481,
    Int.ofNat 25224010, Int.ofNat 44970277, Int.negSucc 29524116, Int.ofNat 15733826, Int.negSucc 5728874, Int.negSucc 35508596, Int.ofNat 36846214, Int.ofNat 14348315,
    Int.negSucc 38209394, Int.ofNat 8745427, Int.ofNat 21230660, Int.negSucc 17044421, Int.negSucc 3488667, Int.ofNat 13809658, Int.negSucc 5836579, Int.negSucc 7001266,
    Int.ofNat 6767315, Int.ofNat 2056364, Int.negSucc 4073806, Int.negSucc 88972, Int.ofNat 1542912, Int.negSucc 171622, Int.negSucc 221296, Int.negSucc 13847,
    Int.negSucc 238201, Int.ofNat 145864, Int.ofNat 311885, Int.negSucc 194932, Int.negSucc 246263, Int.ofNat 218641, Int.ofNat 132910, Int.negSucc 217398,
    Int.negSucc 20981, Int.ofNat 164954, Int.negSucc 49240, Int.negSucc 73413, Int.ofNat 59348, Int.negSucc 337, Int.negSucc 28726, Int.ofNat 20132,
    Int.negSucc 78, Int.negSucc 7702, Int.ofNat 5591, Int.negSucc 1516, Int.negSucc 792, Int.ofNat 1059, Int.negSucc 615, Int.ofNat 194,
    Int.ofNat 1, Int.negSucc 48, Int.ofNat 38, Int.negSucc 20, Int.ofNat 8, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2597147619405, Int.ofNat 4951219249359, Int.negSucc 3817369081852, Int.ofNat 1297140593103, Int.ofNat 2037681437766, Int.negSucc 4589290253671, Int.ofNat 5073392283312, Int.negSucc 3632744414413,
    Int.ofNat 1550674458417, Int.negSucc 53542844781, Int.negSucc 491400983590, Int.ofNat 426170519470, Int.negSucc 210732427816, Int.ofNat 69452704230, Int.negSucc 15737438561, Int.ofNat 2411525025,
    Int.negSucc 137626773, Int.negSucc 24869133, Int.negSucc 27034329, Int.ofNat 15421310, Int.negSucc 23508100, Int.ofNat 19647957, Int.ofNat 26725748, Int.negSucc 44420716,
    Int.ofNat 5441510, Int.ofNat 30213160, Int.negSucc 24048605, Int.negSucc 4410860, Int.ofNat 22131189, Int.negSucc 11474065, Int.negSucc 11280336, Int.ofNat 15187360,
    Int.ofNat 1400966, Int.negSucc 11967261, Int.ofNat 2968770, Int.ofNat 7298713, Int.negSucc 2829961, Int.negSucc 3902562, Int.ofNat 1232080, Int.ofNat 2042329,
    Int.negSucc 38671, Int.negSucc 1136544, Int.negSucc 448349, Int.ofNat 717904, Int.ofNat 504305, Int.negSucc 535469, Int.negSucc 362583, Int.ofNat 432209,
    Int.ofNat 148660, Int.negSucc 312599, Int.ofNat 35541, Int.ofNat 158700, Int.negSucc 105484, Int.negSucc 25220, Int.ofNat 66828, Int.negSucc 29099,
    Int.negSucc 8378, Int.ofNat 17555, Int.negSucc 9544, Int.ofNat 774, Int.ofNat 2506, Int.negSucc 2191, Int.ofNat 985, Int.negSucc 191,
    Int.negSucc 93, Int.ofNat 118, Int.negSucc 73, Int.ofNat 34, Int.negSucc 13, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3476691014052, Int.ofNat 6927891827210, Int.negSucc 6491036206492, Int.ofNat 5044499483619, Int.negSucc 2618137693869, Int.ofNat 87613073716, Int.ofNat 1506664448813, Int.negSucc 1784428838753,
    Int.ofNat 1181419298159, Int.negSucc 428144771778, Int.negSucc 22229785286, Int.ofNat 138457464162, Int.negSucc 95540389409, Int.ofNat 37887072515, Int.negSucc 9743082714, Int.ofNat 1715744574,
    Int.negSucc 156203286, Int.negSucc 57230849, Int.ofNat 9456922, Int.ofNat 9359159, Int.negSucc 14476331, Int.ofNat 44605477, Int.negSucc 40795105, Int.negSucc 13437828,
    Int.ofNat 50583756, Int.negSucc 29419047, Int.negSucc 14161977, Int.ofNat 33630437, Int.negSucc 14393393, Int.negSucc 16583309, Int.ofNat 20633888, Int.ofNat 228051,
    Int.negSucc 15545060, Int.ofNat 7769821, Int.ofNat 9068461, Int.negSucc 8367989, Int.negSucc 4836152, Int.ofNat 5638136, Int.ofNat 2777572, Int.negSucc 2849862,
    Int.negSucc 1848217, Int.ofNat 1149390, Int.ofNat 1342000, Int.negSucc 408739, Int.negSucc 980714, Int.ofNat 220999, Int.ofNat 661792, Int.negSucc 254705,
    Int.negSucc 355050, Int.ofNat 284486, Int.ofNat 94884, Int.negSucc 208542, Int.ofNat 51592, Int.ofNat 74143, Int.negSucc 66279, Int.ofNat 10884,
    Int.ofNat 20245, Int.negSucc 18238, Int.ofNat 5657, Int.ofNat 1891, Int.negSucc 3233, Int.ofNat 1906, Int.negSucc 596, Int.negSucc 18,
    Int.ofNat 153, Int.negSucc 115, Int.ofNat 59, Int.negSucc 24, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6565044285969, Int.negSucc 12681662714404, Int.ofNat 10500522009237, Int.negSucc 5545789003549, Int.negSucc 1084653969367, Int.ofNat 6267718765829, Int.negSucc 7537032185769, Int.ofNat 5214013377668,
    Int.negSucc 1748467282157, Int.negSucc 614987722719, Int.ofNat 1285812414243, Int.negSucc 950692384468, Int.ofNat 446646248154, Int.negSucc 144326139333, Int.ofNat 32416552469, Int.negSucc 4973079870,
    Int.ofNat 366988776, Int.ofNat 18525865, Int.ofNat 57011812, Int.negSucc 34655933, Int.ofNat 19688289, Int.negSucc 14442842, Int.negSucc 27126782, Int.ofNat 52554159,
    Int.negSucc 24223657, Int.negSucc 17776270, Int.ofNat 35695820, Int.negSucc 20280613, Int.negSucc 13359831, Int.ofNat 25714455, Int.negSucc 5577915, Int.negSucc 15996196,
    Int.ofNat 11942889, Int.ofNat 7872665, Int.negSucc 10976702, Int.negSucc 4153819, Int.ofNat 7609331, Int.ofNat 2785896, Int.negSucc 4391927, Int.negSucc 2152928,
    Int.ofNat 2231063, Int.ofNat 1659044, Int.negSucc 1099413, Int.negSucc 1195612, Int.ofNat 647794, Int.ofNat 759071, Int.negSucc 509427, Int.negSucc 370436,
    Int.ofNat 416425, Int.ofNat 80118, Int.negSucc 262390, Int.ofNat 66023, Int.ofNat 92969, Int.negSucc 76731, Int.ofNat 4821, Int.ofNat 28475,
    Int.negSucc 19219, Int.ofNat 2176, Int.ofNat 4714, Int.negSucc 3865, Int.ofNat 1292, Int.ofNat 108, Int.negSucc 385, Int.ofNat 243,
    Int.negSucc 91, Int.ofNat 18, Int.ofNat 2, Int.negSucc 3, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1742133162015, Int.ofNat 3244010128881, Int.negSucc 2207821151488, Int.ofNat 55738725945, Int.ofNat 2580574344590, Int.negSucc 4289627659726, Int.ofNat 4129732583829, Int.negSucc 2488727404051,
    Int.ofNat 619595282620, Int.ofNat 492403436383, Int.negSucc 716646956395, Int.ofNat 483449242999, Int.negSucc 214326124413, Int.ofNat 66139453836, Int.negSucc 14317301792, Int.ofNat 2119180371,
    Int.negSucc 168430560, Int.ofNat 29476823, Int.negSucc 25205372, Int.negSucc 15976894, Int.ofNat 32659622, Int.negSucc 40094020, Int.ofNat 40659425, Int.negSucc 4483561,
    Int.negSucc 39835977, Int.ofNat 43130286, Int.negSucc 10898435, Int.negSucc 23608188, Int.ofNat 30191257, Int.negSucc 6161456, Int.negSucc 18344446, Int.ofNat 17440310,
    Int.ofNat 5057713, Int.negSucc 16400328, Int.negSucc 250153, Int.ofNat 12488888, Int.ofNat 181945, Int.negSucc 8811589, Int.negSucc 902575, Int.ofNat 5820142,
    Int.ofNat 1163396, Int.negSucc 3654761, Int.negSucc 989998, Int.ofNat 2302476, Int.ofNat 603583, Int.negSucc 1509187, Int.negSucc 185275, Int.ofNat 964888,
    Int.negSucc 123910, Int.negSucc 507628, Int.ofNat 244276, Int.ofNat 153909, Int.negSucc 189849, Int.ofNat 27088, Int.ofNat 69723, Int.negSucc 51427,
    Int.ofNat 3972, Int.ofNat 16430, Int.negSucc 12454, Int.ofNat 3147, Int.ofNat 1625, Int.negSucc 2108, Int.ofNat 1122, Int.negSucc 308,
    Int.negSucc 31, Int.ofNat 90, Int.negSucc 61, Int.ofNat 29, Int.negSucc 11, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc4_p4 : List (List Int) := [
  [
    Int.negSucc 3037925849421, Int.ofNat 5920750065297, Int.negSucc 5164135528574, Int.ofNat 3435764797755, Int.negSucc 1088618082422, Int.negSucc 838614448558, Int.ofNat 1519397462638, Int.negSucc 1037525380198,
    Int.ofNat 160284952057, Int.ofNat 415726049197, Int.negSucc 513585762768, Int.ofNat 344660118855, Int.negSucc 156531544657, Int.ofNat 49943465463, Int.negSucc 11146405092, Int.ofNat 1704022363,
    Int.negSucc 135204400, Int.ofNat 3351618, Int.negSucc 43663779, Int.ofNat 44181975, Int.negSucc 27590838, Int.ofNat 10836586, Int.ofNat 15647846, Int.negSucc 39697057,
    Int.ofNat 37163213, Int.negSucc 5395678, Int.negSucc 29177499, Int.ofNat 35907466, Int.negSucc 8387761, Int.negSucc 23013914, Int.ofNat 24240282, Int.ofNat 741810,
    Int.negSucc 19244178, Int.ofNat 9080686, Int.ofNat 11364473, Int.negSucc 8825950, Int.negSucc 7226919, Int.ofNat 5793283, Int.ofNat 5372484, Int.negSucc 3333944,
    Int.negSucc 4048553, Int.ofNat 1927767, Int.ofNat 2863834, Int.negSucc 1270667, Int.negSucc 1858284, Int.ofNat 997537, Int.ofNat 1023805, Int.negSucc 816632,
    Int.negSucc 368121, Int.ofNat 572860, Int.negSucc 34129, Int.negSucc 277276, Int.ofNat 152918, Int.ofNat 48631, Int.negSucc 93286, Int.ofNat 35800,
    Int.ofNat 13641, Int.negSucc 22376, Int.ofNat 10609, Int.negSucc 214, Int.negSucc 3133, Int.ofNat 2412, Int.negSucc 989, Int.ofNat 151,
    Int.ofNat 115, Int.negSucc 122, Int.ofNat 71, Int.negSucc 32, Int.ofNat 12, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3139156727077, Int.negSucc 6048566870041, Int.ofNat 4985457120746, Int.negSucc 2651952169674, Int.negSucc 382437437410, Int.ofNat 2653910917634, Int.negSucc 3087331425493, Int.ofNat 1936410463485,
    Int.negSucc 384333000449, Int.negSucc 572700456529, Int.ofNat 743479304862, Int.negSucc 497137351733, Int.ofNat 222697243379, Int.negSucc 69921580158, Int.ofNat 15404614830, Int.negSucc 2338561283,
    Int.ofNat 198242228, Int.negSucc 15560351, Int.ofNat 28843401, Int.negSucc 599662, Int.negSucc 19569627, Int.ofNat 25590846, Int.negSucc 26059777, Int.ofNat 11603018,
    Int.ofNat 13570702, Int.negSucc 28389676, Int.ofNat 20915232, Int.ofNat 1214576, Int.negSucc 22421341, Int.ofNat 21540399, Int.ofNat 2388902, Int.negSucc 19890271,
    Int.ofNat 11255272, Int.ofNat 9471227, Int.negSucc 12962667, Int.negSucc 3348560, Int.ofNat 9634296, Int.ofNat 1930694, Int.negSucc 6281591, Int.negSucc 1911995,
    Int.ofNat 4062862, Int.ofNat 1687096, Int.negSucc 2717771, Int.negSucc 1132077, Int.ofNat 1860090, Int.ofNat 484610, Int.negSucc 1216641, Int.ofNat 29576,
    Int.ofNat 665417, Int.negSucc 263781, Int.negSucc 232194, Int.ofNat 232351, Int.negSucc 6344, Int.negSucc 95114, Int.ofNat 56203, Int.ofNat 2787,
    Int.negSucc 22250, Int.ofNat 13537, Int.negSucc 2058, Int.negSucc 2662, Int.ofNat 2503, Int.negSucc 1137, Int.ofNat 230, Int.ofNat 88,
    Int.negSucc 117, Int.ofNat 72, Int.negSucc 33, Int.ofNat 13, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1020920485976, Int.ofNat 1954637795273, Int.negSucc 1529768796724, Int.ofNat 569132229353, Int.ofNat 696656290364, Int.negSucc 1639377466197, Int.ofNat 1777052192965, Int.negSucc 1198742552074,
    Int.ofNat 419416279172, Int.ofNat 101837601468, Int.negSucc 254536417314, Int.ofNat 191054411811, Int.negSucc 89815954762, Int.ofNat 28950119189, Int.negSucc 6496712879, Int.ofNat 1002428347,
    Int.negSucc 78099798, Int.negSucc 8148468, Int.ofNat 10462151, Int.negSucc 20856589, Int.ofNat 18719507, Int.negSucc 5798949, Int.negSucc 6087958, Int.ofNat 16111826,
    Int.negSucc 21404357, Int.ofNat 7884862, Int.ofNat 12710463, Int.negSucc 21378402, Int.ofNat 12656271, Int.ofNat 9181515, Int.negSucc 20316895, Int.ofNat 8122377,
    Int.ofNat 11334646, Int.negSucc 15539847, Int.negSucc 1845243, Int.ofNat 14420339, Int.negSucc 1662872, Int.negSucc 10592374, Int.ofNat 1480453, Int.ofNat 7131541,
    Int.negSucc 666580, Int.negSucc 4647512, Int.ofNat 343665, Int.ofNat 2927910, Int.negSucc 440316, Int.negSucc 1691802, Int.ofNat 592856, Int.ofNat 793093,
    Int.negSucc 559721, Int.negSucc 213423, Int.ofNat 349878, Int.negSucc 49035, Int.negSucc 125403, Int.ofNat 81791, Int.ofNat 5164, Int.negSucc 32674,
    Int.ofNat 16942, Int.ofNat 416, Int.negSucc 5464, Int.ofNat 3374, Int.negSucc 728, Int.negSucc 374, Int.ofNat 429, Int.negSucc 212,
    Int.ofNat 58, Int.ofNat 0, Int.negSucc 10, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 378931892159, Int.ofNat 734976716793, Int.negSucc 662832585018, Int.ofNat 552319855453, Int.negSucc 448730358548, Int.ofNat 397304687961, Int.negSucc 391305976225, Int.ofNat 377331474032,
    Int.negSucc 314511017536, Int.ofNat 213138956219, Int.negSucc 114310282671, Int.ofNat 47680249535, Int.negSucc 15191897294, Int.ofNat 3614254469, Int.negSucc 615208440, Int.ofNat 71167021,
    Int.negSucc 10494964, Int.ofNat 8949197, Int.negSucc 8370211, Int.ofNat 3586278, Int.ofNat 2517193, Int.negSucc 9367813, Int.ofNat 7026826, Int.negSucc 2910398,
    Int.negSucc 2197006, Int.ofNat 10065329, Int.negSucc 9652751, Int.ofNat 2148886, Int.ofNat 9986938, Int.negSucc 14685464, Int.ofNat 1605054, Int.ofNat 12200749,
    Int.negSucc 12145263, Int.negSucc 1741801, Int.ofNat 14984987, Int.negSucc 5444202, Int.negSucc 12501335, Int.ofNat 6830265, Int.ofNat 8723182, Int.negSucc 5322686,
    Int.negSucc 5563483, Int.ofNat 3573564, Int.ofNat 3283649, Int.negSucc 2426749, Int.negSucc 1672001, Int.ofNat 1696809, Int.ofNat 584147, Int.negSucc 1078694,
    Int.ofNat 21557, Int.ofNat 522222, Int.negSucc 212022, Int.negSucc 139265, Int.ofNat 155317, Int.negSucc 21064, Int.negSucc 49028, Int.ofNat 35001,
    Int.negSucc 3335, Int.negSucc 9739, Int.ofNat 7317, Int.negSucc 1901, Int.negSucc 815, Int.ofNat 1102, Int.negSucc 588, Int.ofNat 165,
    Int.ofNat 10, Int.negSucc 43, Int.ofNat 30, Int.negSucc 14, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 607176451235, Int.negSucc 1172170521938, Int.ofNat 994566350270, Int.negSucc 629979576711, Int.ofNat 177873964365, Int.ofNat 144882794816, Int.negSucc 201067244594, Int.ofNat 53782376360,
    Int.ofNat 118610078279, Int.negSucc 190619504827, Int.ofNat 159809012980, Int.negSucc 91289696354, Int.ofNat 37550044253, Int.negSucc 11164517678, Int.ofNat 2362360353, Int.negSucc 344448539,
    Int.ofNat 26474036, Int.negSucc 740467, Int.ofNat 743018, Int.ofNat 508587, Int.negSucc 1790136, Int.negSucc 132283, Int.ofNat 4135007, Int.negSucc 3607984,
    Int.ofNat 3099123, Int.ofNat 1523343, Int.negSucc 6052932, Int.ofNat 5816103, Int.negSucc 3728188, Int.negSucc 4921547, Int.ofNat 10686623, Int.negSucc 4291032,
    Int.negSucc 5728536, Int.ofNat 11407211, Int.negSucc 3541207, Int.negSucc 11940777, Int.ofNat 8676020, Int.ofNat 8672484, Int.negSucc 8751675, Int.negSucc 5077459,
    Int.ofNat 6621409, Int.ofNat 2464778, Int.negSucc 4423519, Int.negSucc 807275, Int.ofNat 2726591, Int.negSucc 131009, Int.negSucc 1447320, Int.ofNat 492851,
    Int.ofNat 545051, Int.negSucc 439777, Int.negSucc 57766, Int.ofNat 217064, Int.negSucc 82606, Int.negSucc 42587, Int.ofNat 54379, Int.negSucc 16324,
    Int.negSucc 8801, Int.ofNat 10977, Int.negSucc 4517, Int.negSucc 182, Int.ofNat 1416, Int.negSucc 982, Int.ofNat 369, Int.negSucc 43,
    Int.negSucc 49, Int.ofNat 47, Int.negSucc 26, Int.ofNat 11, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 354494508302, Int.ofNat 685742131588, Int.negSucc 576578018115, Int.ofNat 334285247374, Int.negSucc 15405850174, Int.negSucc 229765176321, Int.ofNat 288551280974, Int.negSucc 183508290864,
    Int.ofNat 33362153928, Int.ofNat 60218813834, Int.negSucc 76286357050, Int.ofNat 50903051576, Int.negSucc 22858924399, Int.ofNat 7207086250, Int.negSucc 1596774369, Int.ofNat 244038620,
    Int.negSucc 21358897, Int.ofNat 845531, Int.negSucc 2141226, Int.ofNat 1408514, Int.ofNat 700181, Int.ofNat 611281, Int.ofNat 1618166, Int.negSucc 3247295,
    Int.ofNat 3023633, Int.negSucc 3542128, Int.negSucc 449345, Int.ofNat 3798084, Int.negSucc 5733999, Int.ofNat 5277829, Int.ofNat 2587218, Int.negSucc 8318968,
    Int.ofNat 6227532, Int.ofNat 1256997, Int.negSucc 10628136, Int.ofNat 7018970, Int.ofNat 8808654, Int.negSucc 10186968, Int.negSucc 4740206, Int.ofNat 8926893,
    Int.ofNat 1468333, Int.negSucc 6148915, Int.ofNat 347931, Int.ofNat 3563783, Int.negSucc 1046287, Int.negSucc 1642745, Int.ofNat 1030467, Int.ofNat 451286,
    Int.negSucc 654037, Int.ofNat 71282, Int.ofNat 250258, Int.negSucc 148468, Int.negSucc 22772, Int.ofNat 67236, Int.negSucc 29778, Int.negSucc 5321,
    Int.ofNat 12911, Int.negSucc 6622, Int.ofNat 597, Int.ofNat 1440, Int.negSucc 1172, Int.ofNat 485, Int.negSucc 80, Int.negSucc 47,
    Int.ofNat 52, Int.negSucc 30, Int.ofNat 13, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 117827230571, Int.negSucc 229170707328, Int.ofNat 190099389356, Int.negSucc 90833705247, Int.negSucc 51761264845, Int.ofNat 172512023668, Int.negSucc 211705193818, Int.ofNat 165946467122,
    Int.negSucc 83446683946, Int.ofNat 17083018120, Int.ofNat 12280082482, Int.negSucc 14596093208, Int.ofNat 7999287435, Int.negSucc 2807606717, Int.ofNat 668310347, Int.negSucc 108786245,
    Int.ofNat 9310127, Int.ofNat 2514924, Int.negSucc 1427765, Int.ofNat 3343154, Int.negSucc 3431136, Int.ofNat 2173437, Int.negSucc 2303447, Int.negSucc 428374,
    Int.ofNat 2347311, Int.negSucc 4377061, Int.ofNat 4663872, Int.negSucc 1168182, Int.negSucc 1697877, Int.ofNat 5532014, Int.negSucc 6306481, Int.ofNat 158125,
    Int.ofNat 5489333, Int.negSucc 7384902, Int.ofNat 2686661, Int.ofNat 8313498, Int.negSucc 9014911, Int.negSucc 4543043, Int.ofNat 9882218, Int.ofNat 544966,
    Int.negSucc 7351844, Int.ofNat 1632757, Int.ofNat 4160424, Int.negSucc 2118554, Int.negSucc 1672594, Int.ofNat 1647211, Int.ofNat 247099, Int.negSucc 879801,
    Int.ofNat 254226, Int.ofNat 271812, Int.negSucc 231376, Int.ofNat 6545, Int.ofNat 82941, Int.negSucc 47199, Int.negSucc 1637, Int.ofNat 16204,
    Int.negSucc 9333, Int.ofNat 1120, Int.ofNat 1859, Int.negSucc 1522, Int.ofNat 571, Int.negSucc 41, Int.negSucc 93, Int.ofNat 73,
    Int.negSucc 33, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 9872420662, Int.ofNat 20008309938, Int.negSucc 13291122050, Int.negSucc 13087193238, Int.ofNat 58435794007, Int.negSucc 102711404123, Int.ofNat 121205746189, Int.negSucc 105305237927,
    Int.ofNat 68201379120, Int.negSucc 31569556904, Int.ofNat 8789574246, Int.negSucc 4693192, Int.negSucc 1310836715, Int.ofNat 669194783, Int.negSucc 186624847, Int.ofNat 32182858,
    Int.negSucc 60475, Int.negSucc 3094872, Int.ofNat 1447472, Int.negSucc 971607, Int.negSucc 1169605, Int.ofNat 2128298, Int.negSucc 3135139, Int.ofNat 3279635,
    Int.negSucc 2071188, Int.ofNat 624262, Int.ofNat 2993317, Int.negSucc 4804666, Int.ofNat 3803329, Int.negSucc 1298484, Int.negSucc 4018528, Int.ofNat 6489964,
    Int.negSucc 3113246, Int.negSucc 2238666, Int.ofNat 7238410, Int.negSucc 5401198, Int.negSucc 4969526, Int.ofNat 8944939, Int.ofNat 459350, Int.negSucc 7644748,
    Int.ofNat 2453694, Int.ofNat 4368334, Int.negSucc 3031538, Int.negSucc 1492345, Int.ofNat 2203173, Int.negSucc 84941, Int.negSucc 1053660, Int.ofNat 497722,
    Int.ofNat 248689, Int.negSucc 328806, Int.ofNat 61715, Int.ofNat 94477, Int.negSucc 73432, Int.ofNat 7750, Int.ofNat 20018, Int.negSucc 14393,
    Int.ofNat 2766, Int.ofNat 2406, Int.negSucc 2314, Int.ofNat 904, Int.negSucc 39, Int.negSucc 181, Int.ofNat 133, Int.negSucc 54,
    Int.ofNat 12, Int.ofNat 1, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc4_p5 : List (List Int) := [
  [
    Int.negSucc 15811541822, Int.ofNat 30229831031, Int.negSucc 28392997880, Int.ofNat 30994682724, Int.negSucc 40337607852, Int.ofNat 52317841739, Int.negSucc 58478693940, Int.ofNat 53091863014,
    Int.negSucc 38170953395, Int.ofNat 21229983909, Int.negSucc 8778821194, Int.ofNat 2478210776, Int.negSucc 361439969, Int.negSucc 31095504, Int.ofNat 29384129, Int.negSucc 8164094,
    Int.ofNat 1627943, Int.negSucc 1917956, Int.ofNat 2396267, Int.negSucc 2769031, Int.ofNat 2359655, Int.negSucc 1208785, Int.negSucc 26488, Int.ofNat 2098803,
    Int.negSucc 2879425, Int.ofNat 3209815, Int.negSucc 2523106, Int.negSucc 376506, Int.ofNat 2828235, Int.negSucc 4500544, Int.ofNat 3684898, Int.ofNat 990142,
    Int.negSucc 4858885, Int.ofNat 5040685, Int.negSucc 1196191, Int.negSucc 5455048, Int.ofNat 6697456, Int.ofNat 1330454, Int.negSucc 7239568, Int.ofNat 2418304,
    Int.ofNat 4405833, Int.negSucc 3499619, Int.negSucc 1299266, Int.ofNat 2573165, Int.negSucc 418436, Int.negSucc 1139198, Int.ofNat 736226, Int.ofNat 177832,
    Int.negSucc 410534, Int.ofNat 135928, Int.ofNat 90550, Int.negSucc 101260, Int.ofNat 24559, Int.ofNat 20576, Int.negSucc 20494, Int.ofNat 6206,
    Int.ofNat 2223, Int.negSucc 3232, Int.ofNat 1545, Int.negSucc 207, Int.negSucc 238, Int.ofNat 215, Int.negSucc 99, Int.ofNat 25,
    Int.ofNat 1, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 12839699018, Int.negSucc 24761566820, Int.ofNat 22626926627, Int.negSucc 20908241189, Int.ofNat 21162025342, Int.negSucc 23131498935, Int.ofNat 24361983537, Int.negSucc 22287464205,
    Int.ofNat 16731533129, Int.negSucc 9984017776, Int.ofNat 4605678216, Int.negSucc 1583078044, Int.ofNat 381006857, Int.negSucc 55520529, Int.ofNat 363512, Int.ofNat 3197937,
    Int.negSucc 2129986, Int.ofNat 1192913, Int.negSucc 177104, Int.negSucc 775058, Int.ofNat 2077890, Int.negSucc 2524036, Int.ofNat 2742293, Int.negSucc 2010740,
    Int.ofNat 256450, Int.ofNat 1305654, Int.negSucc 3009643, Int.ofNat 3346504, Int.negSucc 1908286, Int.negSucc 382280, Int.ofNat 3370520, Int.negSucc 4370596,
    Int.ofNat 1801378, Int.ofNat 2107158, Int.negSucc 4977344, Int.ofNat 3692905, Int.ofNat 2480744, Int.negSucc 6186398, Int.ofNat 1654939, Int.ofNat 4350884,
    Int.negSucc 3488614, Int.negSucc 1234472, Int.ofNat 2762278, Int.negSucc 648475, Int.negSucc 1175985, Int.ofNat 925544, Int.ofNat 94492, Int.negSucc 468183,
    Int.ofNat 210348, Int.ofNat 74693, Int.negSucc 124216, Int.ofNat 44536, Int.ofNat 17318, Int.negSucc 25730, Int.ofNat 10608, Int.ofNat 1123,
    Int.negSucc 3888, Int.ofNat 2310, Int.negSucc 540, Int.negSucc 216, Int.ofNat 286, Int.negSucc 155, Int.ofNat 49, Int.negSucc 3,
    Int.negSucc 7, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6317616465, Int.ofNat 12224260735, Int.negSucc 11135736647, Int.ofNat 9857622890, Int.negSucc 9051185700, Int.ofNat 8926329269, Int.negSucc 8869887910, Int.ofNat 7993272110,
    Int.negSucc 6064316833, Int.ofNat 3715356224, Int.negSucc 1787246117, Int.ofNat 655911860, Int.negSucc 177140944, Int.ofNat 33435181, Int.negSucc 4245267, Int.ofNat 1124929,
    Int.negSucc 1504980, Int.ofNat 2157263, Int.negSucc 2163057, Int.ofNat 2011962, Int.negSucc 1275910, Int.ofNat 124083, Int.ofNat 989731, Int.negSucc 2212742,
    Int.ofNat 2593478, Int.negSucc 2176621, Int.ofNat 886284, Int.ofNat 1198761, Int.negSucc 2701039, Int.ofNat 3072110, Int.negSucc 1793799, Int.negSucc 1151505,
    Int.ofNat 3500179, Int.negSucc 3345362, Int.ofNat 663168, Int.ofNat 3255503, Int.negSucc 4518216, Int.ofNat 437865, Int.ofNat 4109265, Int.negSucc 3007158,
    Int.negSucc 1309204, Int.ofNat 2764353, Int.negSucc 731519, Int.negSucc 1190691, Int.ofNat 1050143, Int.ofNat 24054, Int.negSucc 507248, Int.ofNat 275295,
    Int.ofNat 54512, Int.negSucc 142050, Int.ofNat 64397, Int.ofNat 11905, Int.negSucc 29764, Int.ofNat 15176, Int.negSucc 543, Int.negSucc 4232,
    Int.ofNat 3055, Int.negSucc 959, Int.negSucc 127, Int.ofNat 333, Int.negSucc 211, Int.ofNat 79, Int.negSucc 13, Int.negSucc 6,
    Int.ofNat 7, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2412315604, Int.negSucc 4677206438, Int.ofNat 4266204878, Int.negSucc 3724916990, Int.ofNat 3270936124, Int.negSucc 3021347371, Int.ofNat 2843904847, Int.negSucc 2489798289,
    Int.ofNat 1871802054, Int.negSucc 1151470168, Int.ofNat 562449264, Int.negSucc 212884581, Int.ofNat 61449468, Int.negSucc 13901018, Int.ofNat 3400364, Int.negSucc 1497915,
    Int.ofNat 977826, Int.negSucc 299640, Int.negSucc 497380, Int.ofNat 1209047, Int.negSucc 1870576, Int.ofNat 1997546, Int.negSucc 1740390, Int.ofNat 881891,
    Int.ofNat 383391, Int.negSucc 1556207, Int.ofNat 2381113, Int.negSucc 2199849, Int.ofNat 923568, Int.ofNat 894883, Int.negSucc 2532945, Int.ofNat 2823735,
    Int.negSucc 1097631, Int.negSucc 1515024, Int.ofNat 3194002, Int.negSucc 2516891, Int.negSucc 818224, Int.ofNat 3600285, Int.negSucc 2146034, Int.negSucc 1478986,
    Int.ofNat 2568177, Int.negSucc 646628, Int.negSucc 1191319, Int.ofNat 1094406, Int.negSucc 17103, Int.negSucc 529752, Int.ofNat 324307, Int.ofNat 34906,
    Int.negSucc 155260, Int.ofNat 82577, Int.ofNat 5550, Int.negSucc 32829, Int.ofNat 19630, Int.negSucc 2506, Int.negSucc 4355, Int.ofNat 3758,
    Int.negSucc 1421, Int.ofNat 5, Int.ofNat 361, Int.negSucc 266, Int.ofNat 113, Int.negSucc 25, Int.negSucc 4, Int.ofNat 8,
    Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 771094765, Int.ofNat 1497010315, Int.negSucc 1368231223, Int.ofNat 1189387394, Int.negSucc 1020336469, Int.ofNat 900666072, Int.negSucc 806549974, Int.ofNat 680597649,
    Int.negSucc 500745437, Int.ofNat 305133715, Int.negSucc 148867327, Int.ofNat 56696189, Int.negSucc 16250016, Int.ofNat 3125188, Int.ofNat 221274, Int.negSucc 1094519,
    Int.ofNat 1410295, Int.negSucc 1596666, Int.ofNat 1436223, Int.negSucc 1100549, Int.ofNat 414183, Int.ofNat 393579, Int.negSucc 1184879, Int.ofNat 1767344,
    Int.negSucc 1792600, Int.ofNat 1258608, Int.negSucc 161140, Int.negSucc 1132466, Int.ofNat 2045936, Int.negSucc 2042788, Int.ofNat 968139, Int.ofNat 833322,
    Int.negSucc 2324603, Int.ofNat 2249841, Int.negSucc 608714, Int.negSucc 1675847, Int.ofNat 2791651, Int.negSucc 1103554, Int.negSucc 1640183, Int.ofNat 2189173,
    Int.negSucc 413502, Int.negSucc 1177515, Int.ofNat 1050562, Int.negSucc 17166, Int.negSucc 536918, Int.ofNat 350743, Int.ofNat 20467, Int.negSucc 163743,
    Int.ofNat 97334, Int.negSucc 777, Int.negSucc 34970, Int.ofNat 23731, Int.negSucc 4602, Int.negSucc 4302, Int.ofNat 4410, Int.negSucc 1908,
    Int.ofNat 170, Int.ofNat 374, Int.negSucc 319, Int.ofNat 149, Int.negSucc 40, Int.negSucc 1, Int.ofNat 9, Int.negSucc 6,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 212991766, Int.negSucc 413683172, Int.ofNat 378517915, Int.negSucc 328092698, Int.ofNat 277032891, Int.negSucc 235833116, Int.ofNat 201546501, Int.negSucc 162987641,
    Int.ofNat 116133677, Int.negSucc 68929385, Int.ofNat 32610142, Int.negSucc 11576245, Int.ofNat 2450621, Int.ofNat 346261, Int.negSucc 886796, Int.ofNat 653054,
    Int.negSucc 299783, Int.negSucc 228377, Int.ofNat 714996, Int.negSucc 1155903, Int.ofNat 1416878, Int.negSucc 1353078, Int.ofNat 1005410, Int.negSucc 282878,
    Int.negSucc 544728, Int.ofNat 1314958, Int.negSucc 1668936, Int.ofNat 1399161, Int.negSucc 505433, Int.negSucc 742905, Int.ofNat 1686045, Int.negSucc 1848374,
    Int.ofNat 848729, Int.ofNat 772111, Int.negSucc 1885188, Int.ofNat 1758312, Int.negSucc 119533, Int.negSucc 1670387, Int.ofNat 1667036, Int.negSucc 94727,
    Int.negSucc 1135397, Int.ofNat 924332, Int.ofNat 24381, Int.negSucc 529835, Int.ofNat 350762, Int.ofNat 15143, Int.negSucc 167781, Int.ofNat 106932,
    Int.negSucc 5903, Int.negSucc 36262, Int.ofNat 27145, Int.negSucc 6619, Int.negSucc 4110, Int.ofNat 4981, Int.negSucc 2397, Int.ofNat 359,
    Int.ofNat 373, Int.negSucc 370, Int.ofNat 188, Int.negSucc 57, Int.ofNat 2, Int.ofNat 9, Int.negSucc 8, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 51463877, Int.ofNat 99928978, Int.negSucc 91371532, Int.ofNat 78879030, Int.negSucc 65677705, Int.ofNat 54175367, Int.negSucc 44349912, Int.ofNat 34331778,
    Int.negSucc 23664201, Int.ofNat 13689307, Int.negSucc 6493709, Int.ofNat 2479247, Int.negSucc 985122, Int.ofNat 652006, Int.negSucc 807218, Int.ofNat 978872,
    Int.negSucc 1097123, Int.ofNat 1090544, Int.negSucc 883912, Int.ofNat 562140, Int.negSucc 30057, Int.negSucc 488256, Int.ofNat 1004846, Int.negSucc 1265736,
    Int.ofNat 1203066, Int.negSucc 765457, Int.negSucc 14119, Int.ofNat 806012, Int.negSucc 1396776, Int.ofNat 1358365, Int.negSucc 690248, Int.negSucc 382355,
    Int.ofNat 1360656, Int.negSucc 1478059, Int.ofNat 696276, Int.ofNat 594184, Int.negSucc 1494075, Int.ofNat 1069373, Int.ofNat 225637, Int.negSucc 1044466,
    Int.ofNat 732985, Int.ofNat 95458, Int.negSucc 507495, Int.ofNat 324363, Int.ofNat 20455, Int.negSucc 167780, Int.ofNat 110254, Int.negSucc 8766,
    Int.negSucc 36905, Int.ofNat 29580, Int.negSucc 8297, Int.negSucc 3849, Int.ofNat 5440, Int.negSucc 2848, Int.ofNat 557, Int.ofNat 359,
    Int.negSucc 416, Int.ofNat 227, Int.negSucc 76, Int.ofNat 7, Int.ofNat 10, Int.negSucc 9, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 11410112, Int.negSucc 22208994, Int.ofNat 20307588, Int.negSucc 17621226, Int.ofNat 14620758, Int.negSucc 11970063, Int.ofNat 9594434, Int.negSucc 7402733,
    Int.ofNat 5211977, Int.negSucc 3361486, Int.ofNat 2033133, Int.negSucc 1305176, Int.ofNat 958335, Int.negSucc 747284, Int.ofNat 574188, Int.negSucc 295442,
    Int.ofNat 25475, Int.ofNat 349339, Int.negSucc 635578, Int.ofNat 910963, Int.negSucc 998323, Int.ofNat 912741, Int.negSucc 619294, Int.ofNat 112396,
    Int.ofNat 415066, Int.negSucc 925255, Int.ofNat 1111500, Int.negSucc 956425, Int.ofNat 402025, Int.ofNat 377871, Int.negSucc 983128, Int.ofNat 1195086,
    Int.negSucc 726453, Int.negSucc 153985, Int.ofNat 918455, Int.negSucc 1120421, Int.ofNat 487615, Int.ofNat 467617, Int.negSucc 891808, Int.ofNat 503693,
    Int.ofNat 175508, Int.negSucc 467434, Int.ofNat 275090, Int.ofNat 34955, Int.negSucc 163753, Int.ofNat 106934, Int.negSucc 8766, Int.negSucc 37093,
    Int.ofNat 30844, Int.negSucc 9407, Int.negSucc 3609, Int.ofNat 5771, Int.negSucc 3225, Int.ofNat 743, Int.ofNat 335, Int.negSucc 455,
    Int.ofNat 265, Int.negSucc 96, Int.ofNat 13, Int.ofNat 9, Int.negSucc 10, Int.ofNat 6, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc4_p6 : List (List Int) := [
  [
    Int.negSucc 2507859, Int.ofNat 4883264, Int.negSucc 4496999, Int.ofNat 3937869, Int.negSucc 3298561, Int.ofNat 2696053, Int.negSucc 2115141, Int.ofNat 1587121,
    Int.negSucc 1045709, Int.ofNat 610813, Int.negSucc 212498, Int.negSucc 36433, Int.ofNat 295656, Int.negSucc 450685, Int.ofNat 644216, Int.negSucc 729807,
    Int.ofNat 796750, Int.negSucc 738165, Int.ofNat 584394, Int.negSucc 336989, Int.negSucc 23914, Int.ofNat 358406, Int.negSucc 703720, Int.ofNat 847095,
    Int.negSucc 828770, Int.ofNat 543743, Int.negSucc 70774, Int.negSucc 428770, Int.ofNat 842586, Int.negSucc 886315, Int.ofNat 589940, Int.ofNat 6870,
    Int.negSucc 620765, Int.ofNat 864711, Int.negSucc 639661, Int.ofNat 15624, Int.ofNat 579207, Int.negSucc 682866, Int.ofNat 270255, Int.ofNat 241784,
    Int.negSucc 408088, Int.ofNat 209614, Int.ofNat 54701, Int.negSucc 155303, Int.ofNat 97343, Int.negSucc 5905, Int.negSucc 36904, Int.ofNat 30844,
    Int.negSucc 9795, Int.negSucc 3467, Int.ofNat 5970, Int.negSucc 3496, Int.ofNat 895, Int.ofNat 309, Int.negSucc 485, Int.ofNat 299,
    Int.negSucc 114, Int.ofNat 20, Int.ofNat 9, Int.negSucc 11, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 241050, Int.negSucc 421839, Int.ofNat 370736, Int.negSucc 217972, Int.ofNat 108018, Int.ofNat 70528, Int.negSucc 184089, Int.ofNat 352920,
    Int.negSucc 444963, Int.ofNat 564478, Int.negSucc 593426, Int.ofNat 622668, Int.negSucc 573601, Int.ofNat 499151, Int.negSucc 370959, Int.ofNat 187876,
    Int.ofNat 4788, Int.negSucc 253844, Int.ofNat 438102, Int.negSucc 628346, Int.ofNat 672887, Int.negSucc 641926, Int.ofNat 447176, Int.negSucc 148014,
    Int.negSucc 192724, Int.ofNat 531052, Int.negSucc 685134, Int.ofNat 667858, Int.negSucc 382919, Int.negSucc 40271, Int.ofNat 445970, Int.negSucc 679646,
    Int.ofNat 560470, Int.negSucc 181498, Int.negSucc 280158, Int.ofNat 551176, Int.negSucc 443681, Int.ofNat 66817, Int.ofNat 276176, Int.negSucc 331190,
    Int.ofNat 136904, Int.ofNat 74368, Int.negSucc 141959, Int.ofNat 82555, Int.negSucc 772, Int.negSucc 36263, Int.ofNat 29580, Int.negSucc 9407,
    Int.negSucc 3467, Int.ofNat 6036, Int.negSucc 3637, Int.ofNat 995, Int.ofNat 287, Int.negSucc 507, Int.ofNat 326, Int.negSucc 131,
    Int.ofNat 26, Int.ofNat 8, Int.negSucc 12, Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 166848, Int.negSucc 323112, Int.ofNat 337029, Int.negSucc 326687, Int.ofNat 330110, Int.negSucc 309247, Int.ofNat 289717, Int.negSucc 250559,
    Int.ofNat 193496, Int.negSucc 124494, Int.ofNat 19857, Int.ofNat 75443, Int.negSucc 212598, Int.ofNat 308581, Int.negSucc 438144, Int.ofNat 491191,
    Int.negSucc 549864, Int.ofNat 506774, Int.negSucc 431750, Int.ofNat 267649, Int.negSucc 57033, Int.negSucc 166562, Int.ofNat 394280, Int.negSucc 513632,
    Int.ofNat 555114, Int.negSucc 419670, Int.ofNat 185447, Int.ofNat 120042, Int.negSucc 397040, Int.ofNat 513866, Int.negSucc 454140, Int.ofNat 187576,
    Int.ofNat 142313, Int.negSucc 383532, Int.ofNat 416402, Int.negSucc 213278, Int.negSucc 80016, Int.ofNat 270470, Int.negSucc 242959, Int.ofNat 66804,
    Int.ofNat 88721, Int.negSucc 123661, Int.ofNat 64252, Int.ofNat 5583, Int.negSucc 34977, Int.ofNat 27146, Int.negSucc 8297, Int.negSucc 3609,
    Int.ofNat 5970, Int.negSucc 3637, Int.ofNat 1029, Int.ofNat 274, Int.negSucc 520, Int.ofNat 345, Int.negSucc 144, Int.ofNat 31,
    Int.ofNat 7, Int.negSucc 13, Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 100992, Int.negSucc 221060, Int.ofNat 215301, Int.negSucc 249122, Int.ofNat 255653, Int.negSucc 302372, Int.ofNat 314971, Int.negSucc 367587,
    Int.ofNat 378559, Int.negSucc 426363, Int.ofNat 422866, Int.negSucc 444338, Int.ofNat 406371, Int.negSucc 375044, Int.ofNat 287243, Int.negSucc 187933,
    Int.ofNat 55678, Int.ofNat 94117, Int.negSucc 227679, Int.ofNat 361167, Int.negSucc 416361, Int.ofNat 436707, Int.negSucc 345348, Int.ofNat 204313,
    Int.ofNat 834, Int.negSucc 207660, Int.ofNat 352249, Int.negSucc 411441, Int.ofNat 320637, Int.negSucc 139366, Int.negSucc 97473, Int.ofNat 282191,
    Int.negSucc 331652, Int.ofNat 233858, Int.negSucc 29669, Int.negSucc 157922, Int.ofNat 228230, Int.negSucc 153354, Int.ofNat 8200, Int.ofNat 94044,
    Int.negSucc 101177, Int.ofNat 44528, Int.ofNat 11903, Int.negSucc 32828, Int.ofNat 23730, Int.negSucc 6619, Int.negSucc 3849, Int.ofNat 5771,
    Int.negSucc 3496, Int.ofNat 995, Int.ofNat 274, Int.negSucc 524, Int.ofNat 355, Int.negSucc 153, Int.ofNat 35, Int.ofNat 7,
    Int.negSucc 13, Int.ofNat 9, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 161302, Int.ofNat 306847, Int.negSucc 317033, Int.ofNat 295895, Int.negSucc 297885, Int.ofNat 268524, Int.negSucc 256135, Int.ofNat 214181,
    Int.negSucc 181202, Int.ofNat 124312, Int.negSucc 66751, Int.negSucc 3640, Int.ofNat 82945, Int.negSucc 155676, Int.ofNat 239020, Int.negSucc 288901,
    Int.ofNat 341590, Int.negSucc 334801, Int.ofNat 317064, Int.negSucc 232129, Int.ofNat 130291, Int.ofNat 8673, Int.negSucc 145975, Int.ofNat 253018,
    Int.negSucc 319060, Int.ofNat 294694, Int.negSucc 212427, Int.ofNat 58568, Int.ofNat 99465, Int.negSucc 221777, Int.ofNat 262600, Int.negSucc 197373,
    Int.ofNat 65182, Int.ofNat 83429, Int.negSucc 171302, Int.ofNat 162607, Int.negSucc 73544, Int.negSucc 32797, Int.ofNat 89076, Int.negSucc 76228,
    Int.ofNat 25588, Int.ofNat 17000, Int.negSucc 29680, Int.ofNat 19610, Int.negSucc 4598, Int.negSucc 4111, Int.ofNat 5440, Int.negSucc 3225,
    Int.ofNat 895, Int.ofNat 287, Int.negSucc 520, Int.ofNat 355, Int.negSucc 155, Int.ofNat 38, Int.ofNat 6, Int.negSucc 14,
    Int.ofNat 10, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 37316, Int.ofNat 79892, Int.negSucc 84491, Int.ofNat 100229, Int.negSucc 113187, Int.ofNat 139120, Int.negSucc 157881, Int.ofNat 191466,
    Int.negSucc 210589, Int.ofNat 244981, Int.negSucc 255419, Int.ofNat 279001, Int.negSucc 268799, Int.ofNat 266339, Int.negSucc 224150, Int.ofNat 183031,
    Int.negSucc 106994, Int.ofNat 29386, Int.ofNat 61516, Int.negSucc 146839, Int.ofNat 209282, Int.negSucc 250468, Int.ofNat 236612, Int.negSucc 192735,
    Int.ofNat 96476, Int.ofNat 9771, Int.negSucc 116819, Int.ofNat 187905, Int.negSucc 199408, Int.ofNat 153722, Int.negSucc 55732, Int.negSucc 48254,
    Int.ofNat 124145, Int.negSucc 138545, Int.ofNat 91218, Int.negSucc 12670, Int.negSucc 54073, Int.ofNat 75182, Int.negSucc 51238, Int.ofNat 9390,
    Int.ofNat 20018, Int.negSucc 25568, Int.ofNat 15135, Int.negSucc 2497, Int.negSucc 4304, Int.ofNat 4981, Int.negSucc 2848, Int.ofNat 743,
    Int.ofNat 309, Int.negSucc 507, Int.ofNat 345, Int.negSucc 153, Int.ofNat 38, Int.ofNat 6, Int.negSucc 14, Int.ofNat 10,
    Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 104405, Int.negSucc 200098, Int.ofNat 207124, Int.negSucc 196386, Int.ofNat 200365, Int.negSucc 185795, Int.ofNat 183786, Int.negSucc 162486,
    Int.ofNat 150295, Int.negSucc 119227, Int.ofNat 92982, Int.negSucc 51209, Int.ofNat 10335, Int.ofNat 37940, Int.negSucc 86904, Int.ofNat 129563,
    Int.negSucc 170357, Int.ofNat 188102, Int.negSucc 198107, Int.ofNat 173194, Int.negSucc 137012, Int.ofNat 70461, Int.ofNat 17, Int.negSucc 73999,
    Int.ofNat 131999, Int.negSucc 157825, Int.ofNat 151475, Int.negSucc 102045, Int.ofNat 34114, Int.ofNat 41939, Int.negSucc 94963, Int.ofNat 110315,
    Int.negSucc 84829, Int.ofNat 30299, Int.ofNat 24684, Int.negSucc 57572, Int.ofNat 55721, Int.negSucc 28779, Int.negSucc 2697, Int.ofNat 20602,
    Int.negSucc 20733, Int.ofNat 10687, Int.negSucc 565, Int.negSucc 4350, Int.ofNat 4409, Int.negSucc 2396, Int.ofNat 557, Int.ofNat 335,
    Int.negSucc 485, Int.ofNat 326, Int.negSucc 144, Int.ofNat 35, Int.ofNat 6, Int.negSucc 14, Int.ofNat 10, Int.negSucc 5,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5663, Int.ofNat 10395, Int.negSucc 5625, Int.negSucc 1491, Int.ofNat 11438, Int.negSucc 25036, Int.ofNat 39242, Int.negSucc 58821,
    Int.ofNat 75290, Int.negSucc 98539, Int.ofNat 113297, Int.negSucc 134987, Int.ofNat 141650, Int.negSucc 153498, Int.ofNat 144435, Int.negSucc 137319,
    Int.ofNat 107490, Int.negSucc 77053, Int.ofNat 30298, Int.ofNat 15622, Int.negSucc 61742, Int.ofNat 100222, Int.negSucc 118824, Int.ofNat 122524,
    Int.negSucc 96534, Int.ofNat 58667, Int.negSucc 4539, Int.negSucc 43037, Int.ofNat 77223, Int.negSucc 86343, Int.ofNat 67620, Int.negSucc 31637,
    Int.negSucc 10671, Int.ofNat 39919, Int.negSucc 48361, Int.ofNat 34970, Int.negSucc 10916, Int.negSucc 10115, Int.ofNat 18932, Int.negSucc 15583,
    Int.ofNat 6633, Int.ofNat 993, Int.negSucc 4199, Int.ofNat 3750, Int.negSucc 1907, Int.ofNat 359, Int.ofNat 359, Int.negSucc 455,
    Int.ofNat 299, Int.negSucc 131, Int.ofNat 31, Int.ofNat 7, Int.negSucc 14, Int.ofNat 10, Int.negSucc 5, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc4_p7 : List (List Int) := [
  [
    Int.negSucc 53403, Int.ofNat 103123, Int.negSucc 107332, Int.ofNat 103991, Int.negSucc 108086, Int.ofNat 104128, Int.negSucc 106589, Int.ofNat 100363,
    Int.negSucc 98858, Int.ofNat 88303, Int.negSucc 80134, Int.ofNat 63518, Int.negSucc 46791, Int.ofNat 24121, Int.ofNat 293, Int.negSucc 25463,
    Int.ofNat 51876, Int.negSucc 71473, Int.ofNat 89191, Int.negSucc 92679, Int.ofNat 90327, Int.negSucc 71444, Int.ofNat 46219, Int.negSucc 11914,
    Int.negSucc 22194, Int.ofNat 49815, Int.negSucc 66855, Int.ofNat 65434, Int.negSucc 50592, Int.ofNat 22636, Int.ofNat 6550, Int.negSucc 29489,
    Int.ofNat 38848, Int.negSucc 32771, Int.ofNat 16887, Int.ofNat 1274, Int.negSucc 13117, Int.ofNat 15610, Int.negSucc 10604, Int.ofNat 3263,
    Int.ofNat 2061, Int.negSucc 3843, Int.ofNat 3044, Int.negSucc 1419, Int.ofNat 170, Int.ofNat 373, Int.negSucc 416, Int.ofNat 265,
    Int.negSucc 114, Int.ofNat 26, Int.ofNat 7, Int.negSucc 13, Int.ofNat 10, Int.negSucc 5, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 22395, Int.negSucc 43742, Int.ofNat 42330, Int.negSucc 38512, Int.ofNat 34687, Int.negSucc 27592, Int.ofNat 21280, Int.negSucc 10510,
    Int.ofNat 1864, Int.ofNat 12317, Int.negSucc 22372, Int.ofNat 38308, Int.negSucc 47528, Int.ofNat 61599, Int.negSucc 66287, Int.ofNat 73219,
    Int.negSucc 69235, Int.ofNat 64124, Int.negSucc 49489, Int.ofNat 31604, Int.negSucc 9907, Int.negSucc 13760, Int.ofNat 32176, Int.negSucc 48008,
    Int.ofNat 51026, Int.negSucc 47786, Int.ofNat 32382, Int.negSucc 13379, Int.negSucc 7312, Int.ofNat 23326, Int.negSucc 29885, Int.ofNat 27594,
    Int.negSucc 16543, Int.ofNat 3426, Int.ofNat 7798, Int.negSucc 12744, Int.ofNat 11442, Int.negSucc 6257, Int.ofNat 747, Int.ofNat 2607,
    Int.negSucc 3314, Int.ofNat 2336, Int.negSucc 967, Int.ofNat 7, Int.ofNat 374, Int.negSucc 370, Int.ofNat 227, Int.negSucc 96,
    Int.ofNat 20, Int.ofNat 8, Int.negSucc 13, Int.ofNat 9, Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 15496, Int.negSucc 29511, Int.ofNat 32010, Int.negSucc 31576, Int.ofNat 34814, Int.negSucc 35216, Int.ofNat 38595, Int.negSucc 39316,
    Int.ofNat 41832, Int.negSucc 41987, Int.ofNat 42226, Int.negSucc 40612, Int.ofNat 37029, Int.negSucc 32472, Int.ofNat 24112, Int.negSucc 16236,
    Int.ofNat 3867, Int.ofNat 5897, Int.negSucc 18816, Int.ofNat 26747, Int.negSucc 34495, Int.ofNat 35836, Int.negSucc 33427, Int.ofNat 25930,
    Int.negSucc 13881, Int.ofNat 1544, Int.ofNat 11867, Int.negSucc 19731, Int.ofNat 23856, Int.negSucc 20767, Int.ofNat 13475, Int.negSucc 3980,
    Int.negSucc 4852, Int.ofNat 9618, Int.negSucc 10399, Int.ofNat 7244, Int.negSucc 2877, Int.negSucc 879, Int.ofNat 2687, Int.negSucc 2677,
    Int.ofNat 1674, Int.negSucc 579, Int.negSucc 116, Int.ofNat 358, Int.negSucc 319, Int.ofNat 188, Int.negSucc 76, Int.ofNat 13,
    Int.ofNat 9, Int.negSucc 12, Int.ofNat 8, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 16717, Int.ofNat 32284, Int.negSucc 32796, Int.ofNat 30902, Int.negSucc 30668, Int.ofNat 27744, Int.negSucc 26476, Int.ofNat 22156,
    Int.negSucc 19496, Int.ofNat 13539, Int.negSucc 9279, Int.ofNat 1886, Int.ofNat 3689, Int.negSucc 11520, Int.ofNat 17296, Int.negSucc 23596,
    Int.ofNat 27575, Int.negSucc 29807, Int.ofNat 29738, Int.negSucc 26075, Int.ofNat 20925, Int.negSucc 12082, Int.ofNat 3664, Int.ofNat 6138,
    Int.negSucc 13089, Int.ofNat 17933, Int.negSucc 18720, Int.ofNat 15674, Int.negSucc 10213, Int.ofNat 2907, Int.ofNat 3167, Int.negSucc 7471,
    Int.ofNat 8501, Int.negSucc 6911, Int.ofNat 3779, Int.negSucc 490, Int.negSucc 1675, Int.ofNat 2427, Int.negSucc 2004, Int.ofNat 1098,
    Int.negSucc 272, Int.negSucc 197, Int.ofNat 328, Int.negSucc 265, Int.ofNat 149, Int.negSucc 57, Int.ofNat 7, Int.ofNat 9,
    Int.negSucc 11, Int.ofNat 8, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1698, Int.negSucc 3429, Int.ofNat 2744, Int.negSucc 2063, Int.ofNat 780, Int.ofNat 664, Int.negSucc 2455, Int.ofNat 4643,
    Int.negSucc 6739, Int.ofNat 9463, Int.negSucc 11448, Int.ofNat 14192, Int.negSucc 15391, Int.ofNat 17296, Int.negSucc 16874, Int.ofNat 16927,
    Int.negSucc 14264, Int.ofNat 11818, Int.negSucc 7113, Int.ofNat 2615, Int.ofNat 2613, Int.negSucc 7236, Int.ofNat 10450, Int.negSucc 12531,
    Int.ofNat 11726, Int.negSucc 9865, Int.ofNat 5609, Int.negSucc 1442, Int.negSucc 2823, Int.ofNat 5568, Int.negSucc 6459, Int.ofNat 5724,
    Int.negSucc 3503, Int.ofNat 1162, Int.ofNat 896, Int.negSucc 1880, Int.ofNat 1956, Int.negSucc 1376, Int.ofNat 633, Int.negSucc 53,
    Int.negSucc 236, Int.ofNat 286, Int.negSucc 211, Int.ofNat 113, Int.negSucc 40, Int.ofNat 2, Int.ofNat 10, Int.negSucc 10,
    Int.ofNat 7, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 5753, Int.negSucc 11000, Int.ofNat 11553, Int.negSucc 11098, Int.ofNat 11619, Int.negSucc 11148, Int.ofNat 11475, Int.negSucc 10862,
    Int.ofNat 10761, Int.negSucc 9839, Int.ofNat 9040, Int.negSucc 7661, Int.ofNat 5964, Int.negSucc 4098, Int.ofNat 1543, Int.ofNat 589,
    Int.negSucc 3540, Int.ofNat 5385, Int.negSucc 7806, Int.ofNat 8577, Int.negSucc 9369, Int.ofNat 8470, Int.negSucc 7050, Int.ofNat 4674,
    Int.negSucc 1706, Int.negSucc 886, Int.ofNat 3537, Int.negSucc 4686, Int.ofNat 5267, Int.negSucc 4358, Int.ofNat 2916, Int.negSucc 1139,
    Int.negSucc 488, Int.ofNat 1380, Int.negSucc 1727, Int.ofNat 1390, Int.negSucc 856, Int.ofNat 286, Int.ofNat 82, Int.negSucc 240,
    Int.ofNat 236, Int.negSucc 161, Int.ofNat 81, Int.negSucc 26, Int.negSucc 1, Int.ofNat 9, Int.negSucc 9, Int.ofNat 6,
    Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3895, Int.ofNat 7455, Int.negSucc 7571, Int.ofNat 7009, Int.negSucc 6871, Int.ofNat 6040, Int.negSucc 5581, Int.ofNat 4434,
    Int.negSucc 3586, Int.ofNat 2120, Int.negSucc 878, Int.negSucc 795, Int.ofNat 2300, Int.negSucc 3896, Int.ofNat 5337, Int.negSucc 6397,
    Int.ofNat 7279, Int.negSucc 7314, Int.ofNat 7162, Int.negSucc 5943, Int.ofNat 4638, Int.negSucc 2525, Int.ofNat 582, Int.ofNat 1433,
    Int.negSucc 2976, Int.ofNat 3794, Int.negSucc 4054, Int.ofNat 3343, Int.negSucc 2387, Int.ofNat 987, Int.ofNat 151, Int.negSucc 991,
    Int.ofNat 1362, Int.negSucc 1237, Int.ofNat 901, Int.negSucc 425, Int.ofNat 68, Int.ofNat 155, Int.negSucc 216, Int.ofNat 186,
    Int.negSucc 117, Int.ofNat 54, Int.negSucc 14, Int.negSucc 4, Int.ofNat 9, Int.negSucc 8, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 207, Int.negSucc 355, Int.ofNat 276, Int.negSucc 75, Int.negSucc 139, Int.ofNat 476, Int.negSucc 815, Int.ofNat 1268,
    Int.negSucc 1694, Int.ofNat 2204, Int.negSucc 2637, Int.ofNat 3091, Int.negSucc 3398, Int.ofNat 3628, Int.negSucc 3641, Int.ofNat 3474,
    Int.negSucc 3060, Int.ofNat 2415, Int.negSucc 1593, Int.ofNat 606, Int.ofNat 365, Int.negSucc 1301, Int.ofNat 1975, Int.negSucc 2376,
    Int.ofNat 2379, Int.negSucc 2027, Int.ofNat 1405, Int.negSucc 617, Int.negSucc 110, Int.ofNat 688, Int.negSucc 970, Int.ofNat 978,
    Int.negSucc 768, Int.ofNat 447, Int.negSucc 147, Int.negSucc 71, Int.ofNat 172, Int.negSucc 181, Int.ofNat 137, Int.negSucc 80,
    Int.ofNat 34, Int.negSucc 6, Int.negSucc 5, Int.ofNat 8, Int.negSucc 6, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc4_p8 : List (List Int) := [
  [
    Int.ofNat 1315, Int.negSucc 2565, Int.ofNat 2640, Int.negSucc 2583, Int.ofNat 2653, Int.negSucc 2587, Int.ofNat 2619, Int.negSucc 2514,
    Int.ofNat 2463, Int.negSucc 2281, Int.ofNat 2094, Int.negSucc 1801, Int.ofNat 1444, Int.negSucc 1034, Int.ofNat 519, Int.negSucc 41,
    Int.negSucc 541, Int.ofNat 974, Int.negSucc 1452, Int.ofNat 1681, Int.negSucc 1860, Int.ofNat 1765, Int.negSucc 1546, Int.ofNat 1150,
    Int.negSucc 644, Int.ofNat 158, Int.ofNat 332, Int.negSucc 624, Int.ofNat 811, Int.negSucc 775, Int.ofNat 631, Int.negSucc 403,
    Int.ofNat 162, Int.ofNat 13, Int.negSucc 129, Int.ofNat 156, Int.negSucc 140, Int.ofNat 95, Int.negSucc 51, Int.ofNat 18,
    Int.negSucc 0, Int.negSucc 6, Int.ofNat 7, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1047, Int.ofNat 2029, Int.negSucc 2056, Int.ofNat 1952, Int.negSucc 1928, Int.ofNat 1775, Int.negSucc 1681, Int.ofNat 1465,
    Int.negSucc 1278, Int.ofNat 990, Int.negSucc 699, Int.ofNat 352, Int.ofNat 23, Int.negSucc 381, Int.ofNat 778, Int.negSucc 1060,
    Int.ofNat 1367, Int.negSucc 1468, Int.ofNat 1566, Int.negSucc 1422, Int.ofNat 1252, Int.negSucc 901, Int.ofNat 533, Int.negSucc 140,
    Int.negSucc 232, Int.ofNat 465, Int.negSucc 642, Int.ofNat 619, Int.negSucc 552, Int.ofNat 371, Int.negSucc 194, Int.ofNat 38,
    Int.ofNat 77, Int.negSucc 117, Int.ofNat 127, Int.negSucc 95, Int.ofNat 62, Int.negSucc 29, Int.ofNat 8, Int.ofNat 2,
    Int.negSucc 6, Int.ofNat 6, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 379, Int.negSucc 731, Int.ofNat 729, Int.negSucc 672, Int.ofNat 636, Int.negSucc 548, Int.ofNat 473, Int.negSucc 352,
    Int.ofNat 233, Int.negSucc 84, Int.negSucc 72, Int.ofNat 231, Int.negSucc 403, Int.ofNat 537, Int.negSucc 683, Int.ofNat 746,
    Int.negSucc 812, Int.ofNat 765, Int.negSucc 712, Int.ofNat 551, Int.negSucc 388, Int.ofNat 172, Int.ofNat 27, Int.negSucc 193,
    Int.ofNat 325, Int.negSucc 360, Int.ofNat 363, Int.negSucc 275, Int.ofNat 185, Int.negSucc 71, Int.negSucc 14, Int.ofNat 66,
    Int.negSucc 91, Int.ofNat 78, Int.negSucc 60, Int.ofNat 33, Int.negSucc 14, Int.ofNat 1, Int.ofNat 4, Int.negSucc 5,
    Int.ofNat 4, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 16, Int.negSucc 35, Int.ofNat 43, Int.negSucc 55, Int.ofNat 73, Int.negSucc 94, Int.ofNat 121, Int.negSucc 148,
    Int.ofNat 181, Int.negSucc 208, Int.ofNat 239, Int.negSucc 258, Int.ofNat 278, Int.negSucc 277, Int.ofNat 274, Int.negSucc 244,
    Int.ofNat 209, Int.negSucc 150, Int.ofNat 88, Int.negSucc 14, Int.negSucc 54, Int.ofNat 113, Int.negSucc 158, Int.ofNat 173,
    Int.negSucc 171, Int.ofNat 138, Int.negSucc 96, Int.ofNat 42, Int.ofNat 3, Int.negSucc 38, Int.ofNat 56, Int.negSucc 56,
    Int.ofNat 47, Int.negSucc 30, Int.ofNat 16, Int.negSucc 4, Int.negSucc 2, Int.ofNat 4, Int.negSucc 4, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 121, Int.ofNat 237, Int.negSucc 243, Int.ofNat 237, Int.negSucc 241, Int.ofNat 232, Int.negSucc 232, Int.ofNat 219,
    Int.negSucc 211, Int.ofNat 191, Int.negSucc 171, Int.ofNat 142, Int.negSucc 108, Int.ofNat 71, Int.negSucc 26, Int.negSucc 12,
    Int.ofNat 59, Int.negSucc 91, Int.ofNat 126, Int.negSucc 139, Int.ofNat 149, Int.negSucc 137, Int.ofNat 117, Int.negSucc 86,
    Int.ofNat 48, Int.negSucc 15, Int.negSucc 17, Int.ofNat 35, Int.negSucc 48, Int.ofNat 46, Int.negSucc 39, Int.ofNat 28,
    Int.negSucc 15, Int.ofNat 6, Int.ofNat 0, Int.negSucc 3, Int.ofNat 4, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 97, Int.negSucc 189, Int.ofNat 192, Int.negSucc 183, Int.ofNat 182, Int.negSucc 170, Int.ofNat 163, Int.negSucc 146,
    Int.ofNat 130, Int.negSucc 108, Int.ofNat 82, Int.negSucc 55, Int.ofNat 21, Int.ofNat 7, Int.negSucc 45, Int.ofNat 69,
    Int.negSucc 100, Int.ofNat 111, Int.negSucc 125, Int.ofNat 117, Int.negSucc 109, Int.ofNat 85, Int.negSucc 58, Int.ofNat 30,
    Int.ofNat 0, Int.negSucc 18, Int.ofNat 36, Int.negSucc 37, Int.ofNat 37, Int.negSucc 28, Int.ofNat 19, Int.negSucc 10,
    Int.ofNat 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 52, Int.ofNat 102, Int.negSucc 103, Int.ofNat 97, Int.negSucc 96, Int.ofNat 88, Int.negSucc 82, Int.ofNat 72,
    Int.negSucc 61, Int.ofNat 47, Int.negSucc 31, Int.ofNat 16, Int.ofNat 4, Int.negSucc 19, Int.ofNat 40, Int.negSucc 51,
    Int.ofNat 66, Int.negSucc 68, Int.ofNat 73, Int.negSucc 64, Int.ofNat 56, Int.negSucc 40, Int.ofNat 23, Int.negSucc 7,
    Int.negSucc 9, Int.ofNat 16, Int.negSucc 24, Int.ofNat 21, Int.negSucc 19, Int.ofNat 13, Int.negSucc 7, Int.ofNat 3,
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 22, Int.negSucc 43, Int.ofNat 44, Int.negSucc 41, Int.ofNat 40, Int.negSucc 37, Int.ofNat 34, Int.negSucc 29,
    Int.ofNat 23, Int.negSucc 17, Int.ofNat 9, Int.negSucc 3, Int.negSucc 6, Int.ofNat 12, Int.negSucc 21, Int.ofNat 25,
    Int.negSucc 31, Int.ofNat 31, Int.negSucc 32, Int.ofNat 27, Int.negSucc 23, Int.ofNat 15, Int.negSucc 7, Int.ofNat 0,
    Int.ofNat 6, Int.negSucc 8, Int.ofNat 11, Int.negSucc 9, Int.ofNat 8, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc4_p9 : List (List Int) := [
  [
    Int.negSucc 8, Int.ofNat 15, Int.negSucc 16, Int.ofNat 15, Int.negSucc 14, Int.ofNat 13, Int.negSucc 11, Int.ofNat 10,
    Int.negSucc 7, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.ofNat 3, Int.negSucc 5, Int.ofNat 9, Int.negSucc 10,
    Int.ofNat 12, Int.negSucc 12, Int.ofNat 12, Int.negSucc 10, Int.ofNat 8, Int.negSucc 5, Int.ofNat 2, Int.ofNat 0,
    Int.negSucc 2, Int.ofNat 3, Int.negSucc 4, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2, Int.negSucc 5, Int.ofNat 5, Int.negSucc 4, Int.ofNat 4, Int.negSucc 4, Int.ofNat 3, Int.negSucc 3,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 3, Int.ofNat 3,
    Int.negSucc 4, Int.ofNat 3, Int.negSucc 4, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LL_bxc4_M : List (List Int) := st_LL_bxc4_p0 ++ st_LL_bxc4_p1 ++ st_LL_bxc4_p2 ++ st_LL_bxc4_p3 ++ st_LL_bxc4_p4 ++ st_LL_bxc4_p5 ++ st_LL_bxc4_p6 ++ st_LL_bxc4_p7 ++ st_LL_bxc4_p8 ++ st_LL_bxc4_p9
def st_LL_bxc4 : List (List Int) × Nat := (st_LL_bxc4_M, 111387938333)
private theorem cert_LL_bxc4_s0 :
    bsCheckConv80Slice (bsPrepBCx true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) 0 (st_LL_bxc4).1 1983 = true := by decide +kernel
private theorem cert_LL_bxc4_s1 :
    bsCheckConv80Slice (bsPrepBCx true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) 16 (st_LL_bxc4).1 711 = true := by decide +kernel
private theorem cert_LL_bxc4_s2 :
    bsCheckConv80Slice (bsPrepBCx true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) 32 (st_LL_bxc4).1 707 = true := by decide +kernel
private theorem cert_LL_bxc4_s3 :
    bsCheckConv80Slice (bsPrepBCx true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) 48 (st_LL_bxc4).1 714 = true := by decide +kernel
private theorem cert_LL_bxc4_s4 :
    bsCheckConv80Slice (bsPrepBCx true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) 64 (st_LL_bxc4).1 702 = true := by decide +kernel
private theorem cert_LL_bxc4_sj :
    bsCheckConv80Join (bsPrepBCx true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) st_LL_bxc4 1983 711 707 714 702 = true := by decide +kernel

theorem cert_LL_bxc4 :
    bTube2DEq (fStageBCxChunk true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs)
      st_LL_bxc4 = true :=
  cert_fStageBCxChunk_split5 true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs st_LL_bxc4
    1983 711 707 714 702 cert_LL_bxc4_s0 cert_LL_bxc4_s1 cert_LL_bxc4_s2 cert_LL_bxc4_s3 cert_LL_bxc4_s4 cert_LL_bxc4_sj

end TruthMines.UnconditionalPrimeGaps

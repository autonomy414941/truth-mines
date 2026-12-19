import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_C2b1

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_ccc6_p0 : List (List Int) := [
  [
    Int.ofNat 324738546802, Int.negSucc 455936620043, Int.ofNat 16302539901, Int.ofNat 371257999166, Int.negSucc 498467864679, Int.ofNat 379123637294, Int.negSucc 174219330410, Int.ofNat 28095353544,
    Int.ofNat 20767319950, Int.negSucc 12290976485, Int.negSucc 5116015654, Int.ofNat 11384092058, Int.negSucc 8937022786, Int.ofNat 4755671918, Int.negSucc 1973472261, Int.ofNat 638127235,
    Int.negSucc 119090109, Int.negSucc 15766795, Int.ofNat 11544601, Int.ofNat 6397388, Int.negSucc 5771145, Int.negSucc 1136536, Int.ofNat 2721547, Int.negSucc 183034,
    Int.negSucc 1138738, Int.ofNat 219854, Int.ofNat 569751, Int.negSucc 310266, Int.negSucc 339614, Int.ofNat 406591, Int.ofNat 87348, Int.negSucc 303789,
    Int.ofNat 113756, Int.ofNat 169805, Int.negSucc 158437, Int.negSucc 90817, Int.ofNat 114022, Int.ofNat 48745, Int.negSucc 63169, Int.negSucc 33526,
    Int.ofNat 21080, Int.ofNat 21792, Int.ofNat 671, Int.negSucc 10174, Int.negSucc 4809, Int.ofNat 7086, Int.ofNat 10709, Int.negSucc 1044,
    Int.negSucc 14182, Int.negSucc 9996, Int.ofNat 4623, Int.ofNat 10512, Int.ofNat 5287, Int.negSucc 1382, Int.negSucc 3809, Int.negSucc 2610,
    Int.negSucc 598, Int.ofNat 520, Int.ofNat 696, Int.ofNat 433, Int.ofNat 151, Int.negSucc 1, Int.negSucc 48, Int.negSucc 42,
    Int.negSucc 24, Int.negSucc 10, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 890067562359, Int.negSucc 1467827285459, Int.ofNat 722232466235, Int.ofNat 36424923825, Int.negSucc 472597830210, Int.ofNat 527229148700, Int.negSucc 361808273006, Int.ofNat 171324759417,
    Int.negSucc 54465771519, Int.ofNat 10816279464, Int.negSucc 3188864809, Int.ofNat 4215102881, Int.negSucc 4555387191, Int.ofNat 3560139123, Int.negSucc 2127508868, Int.ofNat 899409136,
    Int.negSucc 191281086, Int.negSucc 33314339, Int.ofNat 23618334, Int.ofNat 12222553, Int.negSucc 11722215, Int.negSucc 2041587, Int.ofNat 5473466, Int.negSucc 445837,
    Int.negSucc 2269402, Int.ofNat 468214, Int.ofNat 1127546, Int.negSucc 637392, Int.negSucc 664363, Int.ofNat 822176, Int.ofNat 161294, Int.negSucc 606388,
    Int.ofNat 233887, Int.ofNat 333830, Int.negSucc 317816, Int.negSucc 177582, Int.ofNat 227934, Int.ofNat 95836, Int.negSucc 126892, Int.negSucc 66359,
    Int.ofNat 42669, Int.ofNat 43574, Int.ofNat 1312, Int.negSucc 21085, Int.negSucc 9414, Int.ofNat 15141, Int.ofNat 20737, Int.negSucc 2629,
    Int.negSucc 27804, Int.negSucc 20064, Int.ofNat 9220, Int.ofNat 21352, Int.ofNat 10353, Int.negSucc 2936, Int.negSucc 7513, Int.negSucc 5244,
    Int.negSucc 1178, Int.ofNat 1081, Int.ofNat 1370, Int.ofNat 869, Int.ofNat 301, Int.negSucc 8, Int.negSucc 94, Int.negSucc 85,
    Int.negSucc 49, Int.negSucc 21, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1212726974968, Int.negSucc 2233231421482, Int.ofNat 1715209004097, Int.negSucc 1028208662402, Int.ofNat 371389118042, Int.ofNat 91853468264, Int.negSucc 297622815279, Int.ofNat 292025487580,
    Int.negSucc 183054855176, Int.ofNat 71042904697, Int.negSucc 5279345597, Int.negSucc 14756523394, Int.ofNat 11555202188, Int.negSucc 4303187267, Int.ofNat 444346153, Int.ofNat 345476989,
    Int.negSucc 127567948, Int.negSucc 33670325, Int.ofNat 25462378, Int.ofNat 10634349, Int.negSucc 12174343, Int.negSucc 1381143, Int.ofNat 5507560, Int.negSucc 693671,
    Int.negSucc 2231006, Int.ofNat 562518, Int.ofNat 1090094, Int.negSucc 686155, Int.negSucc 621030, Int.ofNat 843795, Int.ofNat 123330, Int.negSucc 602251,
    Int.ofNat 253952, Int.ofNat 318622, Int.negSucc 324528, Int.negSucc 165746, Int.ofNat 230432, Int.ofNat 89860, Int.negSucc 129276, Int.negSucc 63692,
    Int.ofNat 44513, Int.ofNat 43066, Int.ofNat 635, Int.negSucc 22104, Int.negSucc 8804, Int.ofNat 16671, Int.ofNat 19658, Int.negSucc 3736,
    Int.negSucc 27220, Int.negSucc 19859, Int.ofNat 9559, Int.ofNat 21778, Int.ofNat 9851, Int.negSucc 3289, Int.negSucc 7392, Int.negSucc 5226,
    Int.negSucc 1105, Int.ofNat 1151, Int.ofNat 1341, Int.ofNat 863, Int.ofNat 292, Int.negSucc 18, Int.negSucc 91, Int.negSucc 86,
    Int.negSucc 48, Int.negSucc 21, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1381638132862, Int.negSucc 2697795502797, Int.ofNat 2446623841182, Int.negSucc 1929984203594, Int.ofNat 1193622967881, Int.negSucc 442424399995, Int.negSucc 89889528869, Int.ofNat 301912711880,
    Int.negSucc 265701773040, Int.ofNat 135239779284, Int.negSucc 29384442050, Int.negSucc 15411591787, Int.ofNat 18552053728, Int.negSucc 9188172612, Int.ofNat 2403025402, Int.negSucc 132599789,
    Int.negSucc 76731918, Int.negSucc 29954532, Int.ofNat 28221140, Int.ofNat 7908509, Int.negSucc 12709776, Int.negSucc 278037, Int.ofNat 5473480, Int.negSucc 1110748,
    Int.negSucc 2140530, Int.ofNat 720522, Int.ofNat 1019760, Int.negSucc 759632, Int.negSucc 547248, Int.ofNat 870697, Int.ofNat 61935, Int.negSucc 593310,
    Int.ofNat 287982, Int.ofNat 295173, Int.negSucc 340027, Int.negSucc 145403, Int.ofNat 237792, Int.ofNat 77393, Int.negSucc 133527, Int.negSucc 57965,
    Int.ofNat 47615, Int.ofNat 41630, Int.negSucc 1396, Int.negSucc 22218, Int.negSucc 7581, Int.ofNat 17286, Int.ofNat 19056, Int.negSucc 4880,
    Int.negSucc 27638, Int.negSucc 18944, Int.ofNat 10620, Int.ofNat 21770, Int.ofNat 9224, Int.negSucc 3680, Int.negSucc 7428, Int.negSucc 5087,
    Int.negSucc 960, Int.ofNat 1203, Int.ofNat 1333, Int.ofNat 842, Int.ofNat 273, Int.negSucc 26, Int.negSucc 92, Int.negSucc 85,
    Int.negSucc 46, Int.negSucc 20, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 921774946043, Int.negSucc 1931205880205, Int.ofNat 2072653183785, Int.negSucc 2018545137952, Int.ofNat 1625026758071, Int.negSucc 984855921001, Int.ofNat 349076221168, Int.ofNat 65913787401,
    Int.negSucc 207725240535, Int.ofNat 168885542562, Int.negSucc 78585154763, Int.ofNat 15413637443, Int.ofNat 7037190512, Int.negSucc 7144689108, Int.ofNat 2704785757, Int.negSucc 384833346,
    Int.negSucc 42413849, Int.negSucc 23090260, Int.ofNat 31437675, Int.ofNat 3912748, Int.negSucc 13033705, Int.ofNat 1247456, Int.ofNat 5255410, Int.negSucc 1675678,
    Int.negSucc 1957703, Int.ofNat 931574, Int.ofNat 903827, Int.negSucc 850668, Int.negSucc 439382, Int.ofNat 896471, Int.negSucc 23052, Int.negSucc 574510,
    Int.ofNat 334124, Int.ofNat 260229, Int.negSucc 361236, Int.negSucc 115589, Int.ofNat 247603, Int.ofNat 58783, Int.negSucc 138735, Int.negSucc 49271,
    Int.ofNat 51586, Int.ofNat 39108, Int.negSucc 4306, Int.negSucc 21604, Int.negSucc 5975, Int.ofNat 17343, Int.ofNat 18763, Int.negSucc 6231,
    Int.negSucc 28805, Int.negSucc 17311, Int.ofNat 12304, Int.ofNat 21343, Int.ofNat 8452, Int.negSucc 4111, Int.negSucc 7586, Int.negSucc 4827,
    Int.negSucc 751, Int.ofNat 1238, Int.ofNat 1342, Int.ofNat 804, Int.ofNat 246, Int.negSucc 32, Int.negSucc 97, Int.negSucc 83,
    Int.negSucc 45, Int.negSucc 19, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 28994286104, Int.negSucc 99720154546, Int.ofNat 491184221642, Int.negSucc 909617090183, Int.ofNat 1129630461989, Int.negSucc 1037293827414, Int.ofNat 696901750935, Int.negSucc 295191365039,
    Int.ofNat 6123197054, Int.ofNat 109857524035, Int.negSucc 101763889811, Int.ofNat 52827401649, Int.negSucc 15887724124, Int.ofNat 1323820087, Int.ofNat 877765253, Int.negSucc 218369239,
    Int.negSucc 55261625, Int.negSucc 8272730, Int.ofNat 33396374, Int.negSucc 1689864, Int.negSucc 12750464, Int.ofNat 3165316, Int.ofNat 4751662, Int.negSucc 2328555,
    Int.negSucc 1645286, Int.ofNat 1161840, Int.ofNat 725911, Int.negSucc 944003, Int.negSucc 290973, Int.ofNat 912642, Int.negSucc 131709, Int.negSucc 539943,
    Int.ofNat 388143, Int.ofNat 210478, Int.negSucc 383142, Int.negSucc 75213, Int.ofNat 256655, Int.ofNat 33869, Int.negSucc 143531, Int.negSucc 37566,
    Int.ofNat 55951, Int.ofNat 35535, Int.negSucc 7858, Int.negSucc 20626, Int.negSucc 3966, Int.ofNat 17426, Int.ofNat 18291, Int.negSucc 8138,
    Int.negSucc 30041, Int.negSucc 15036, Int.ofNat 14266, Int.ofNat 20721, Int.ofNat 7477, Int.negSucc 4672, Int.negSucc 7736, Int.negSucc 4477,
    Int.negSucc 501, Int.ofNat 1280, Int.ofNat 1347, Int.ofNat 755, Int.ofNat 212, Int.negSucc 39, Int.negSucc 101, Int.negSucc 79,
    Int.negSucc 43, Int.negSucc 18, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 758718408663, Int.ofNat 1382826894480, Int.negSucc 983275646507, Int.ofNat 381248067851, Int.ofNat 242228073654, Int.negSucc 650370111127, Int.ofNat 712404205696, Int.negSucc 497960489124,
    Int.ofNat 204385395932, Int.ofNat 1154981975, Int.negSucc 73299516552, Int.ofNat 60966414810, Int.negSucc 28450782811, Int.ofNat 7856364350, Int.negSucc 980384522, Int.ofNat 31942241,
    Int.negSucc 77765181, Int.ofNat 13097413, Int.ofNat 31094611, Int.negSucc 8412391, Int.negSucc 11201536, Int.ofNat 5308125, Int.ofNat 3809503, Int.negSucc 2983043,
    Int.negSucc 1167704, Int.ofNat 1368102, Int.ofNat 477096, Int.negSucc 1019613, Int.negSucc 99812, Int.ofNat 908205, Int.negSucc 262484, Int.negSucc 481463,
    Int.ofNat 443729, Int.ofNat 140781, Int.negSucc 396660, Int.negSucc 23872, Int.ofNat 258434, Int.ofNat 4608, Int.negSucc 145671, Int.negSucc 23697,
    Int.ofNat 59896, Int.ofNat 30997, Int.negSucc 11002, Int.negSucc 20309, Int.negSucc 1818, Int.ofNat 19005, Int.ofNat 16548, Int.negSucc 11141,
    Int.negSucc 30032, Int.negSucc 12528, Int.ofNat 16022, Int.ofNat 20388, Int.ofNat 6105, Int.negSucc 5475, Int.negSucc 7651, Int.negSucc 4121,
    Int.negSucc 235, Int.ofNat 1374, Int.ofNat 1313, Int.ofNat 702, Int.ofNat 178, Int.negSucc 54, Int.negSucc 102, Int.negSucc 77,
    Int.negSucc 40, Int.negSucc 16, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1025418457889, Int.ofNat 1996624826176, Int.negSucc 1776093653008, Int.ofNat 1307736670006, Int.negSucc 646734191533, Int.ofNat 10185927127, Int.ofNat 374516919799, Int.negSucc 438464803486,
    Int.ofNat 293103999208, Int.negSucc 110831186286, Int.negSucc 1047589495, Int.ofNat 32451069344, Int.negSucc 23245527489, Int.ofNat 8914898391, Int.negSucc 1835449897, Int.ofNat 172811301,
    Int.negSucc 77367301, Int.ofNat 34405678, Int.ofNat 22776934, Int.negSucc 14870423, Int.negSucc 7920058, Int.ofNat 7248593, Int.ofNat 2322182, Int.negSucc 3485684,
    Int.negSucc 509730, Int.ofNat 1491029, Int.ofNat 156088, Int.negSucc 1046819, Int.ofNat 131251, Int.ofNat 863923, Int.negSucc 406988, Int.negSucc 392626,
    Int.ofNat 492263, Int.ofNat 53582, Int.negSucc 398035, Int.ofNat 35659, Int.ofNat 252317, Int.negSucc 28813, Int.negSucc 144538, Int.negSucc 7304,
    Int.ofNat 63101, Int.ofNat 25414, Int.negSucc 14440, Int.negSucc 19974, Int.ofNat 1211, Int.ofNat 20847, Int.ofNat 13585, Int.negSucc 14453,
    Int.negSucc 29233, Int.negSucc 9758, Int.ofNat 17841, Int.ofNat 19994, Int.ofNat 4335, Int.negSucc 6345, Int.negSucc 7398, Int.negSucc 3741,
    Int.ofNat 66, Int.ofNat 1484, Int.ofNat 1247, Int.ofNat 648, Int.ofNat 140, Int.negSucc 72, Int.negSucc 100, Int.negSucc 75,
    Int.negSucc 37, Int.negSucc 14, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p1 : List (List Int) := [
  [
    Int.negSucc 589551971591, Int.ofNat 1220319437595, Int.negSucc 1279144637462, Int.ofNat 1220559228694, Int.negSucc 963950719216, Int.ofNat 561257137437, Int.negSucc 162077666491, Int.negSucc 96685499926,
    Int.ofNat 176914467566, Int.negSucc 137054161824, Int.ofNat 64833477474, Int.negSucc 15347873733, Int.negSucc 2560964215, Int.ofNat 3514902198, Int.negSucc 1130488733, Int.ofNat 108433884,
    Int.negSucc 42454175, Int.ofNat 46207808, Int.ofNat 8330392, Int.negSucc 18625843, Int.negSucc 2734126, Int.ofNat 8336043, Int.ofNat 263816, Int.negSucc 3655966,
    Int.ofNat 302616, Int.ofNat 1471902, Int.negSucc 212911, Int.negSucc 992786, Int.ofNat 382399, Int.ofNat 759571, Int.negSucc 549160, Int.negSucc 268264,
    Int.ofNat 525441, Int.negSucc 49283, Int.negSucc 384406, Int.ofNat 102089, Int.ofNat 236290, Int.negSucc 66174, Int.negSucc 138236, Int.ofNat 11720,
    Int.ofNat 64636, Int.ofNat 18088, Int.negSucc 17873, Int.negSucc 18399, Int.ofNat 4609, Int.ofNat 21864, Int.ofNat 10235, Int.negSucc 17748,
    Int.negSucc 28277, Int.negSucc 6321, Int.ofNat 19847, Int.ofNat 19037, Int.ofNat 2334, Int.negSucc 7123, Int.negSucc 7101, Int.negSucc 3269,
    Int.ofNat 404, Int.ofNat 1564, Int.ofNat 1175, Int.ofNat 583, Int.ofNat 97, Int.negSucc 87, Int.negSucc 98, Int.negSucc 72,
    Int.negSucc 33, Int.negSucc 13, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 93816725137, Int.negSucc 112677057829, Int.negSucc 87860481916, Int.ofNat 337611301163, Int.negSucc 522660513877, Int.ofNat 550076045635, Int.negSucc 414243640876, Int.ofNat 202151451284,
    Int.negSucc 25017989655, Int.negSucc 58907631759, Int.ofNat 63462493795, Int.negSucc 36070001415, Int.ofNat 12500956874, Int.negSucc 2279121095, Int.ofNat 122639362, Int.negSucc 59390654,
    Int.ofNat 9409409, Int.ofNat 42219979, Int.negSucc 7491219, Int.negSucc 17303294, Int.ofNat 3230137, Int.ofNat 7737280, Int.negSucc 2085861, Int.negSucc 3238595,
    Int.ofNat 1180713, Int.ofNat 1241095, Int.negSucc 591511, Int.negSucc 831585, Int.ofNat 625862, Int.ofNat 582316, Int.negSucc 666074, Int.negSucc 108121,
    Int.ofNat 529531, Int.negSucc 161101, Int.negSucc 351156, Int.ofNat 170078, Int.ofNat 209616, Int.negSucc 105699, Int.negSucc 125895, Int.ofNat 32876,
    Int.ofNat 63760, Int.ofNat 9268, Int.negSucc 21513, Int.negSucc 14972, Int.ofNat 8592, Int.ofNat 20894, Int.ofNat 6974, Int.negSucc 20450,
    Int.negSucc 27725, Int.negSucc 1933, Int.ofNat 22131, Int.ofNat 17043, Int.ofNat 284, Int.negSucc 7648, Int.negSucc 6872, Int.negSucc 2647,
    Int.ofNat 773, Int.ofNat 1571, Int.ofNat 1118, Int.ofNat 502, Int.ofNat 48, Int.negSucc 95, Int.negSucc 99, Int.negSucc 67,
    Int.negSucc 29, Int.negSucc 11, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 460638390606, Int.negSucc 876307661409, Int.ofNat 725963624537, Int.negSucc 460055691784, Int.ofNat 131940905706, Int.ofNat 145597330474, Int.negSucc 276358001846, Int.ofNat 251220407381,
    Int.negSucc 143199493009, Int.ofNat 40655703909, Int.ofNat 11860216675, Int.negSucc 20529042186, Int.ofNat 11701099717, Int.negSucc 3707009704, Int.ofNat 665971978, Int.negSucc 141364197,
    Int.ofNat 51452082, Int.ofNat 24524272, Int.negSucc 19495459, Int.negSucc 11009642, Int.ofNat 8130195, Int.ofNat 5269350, Int.negSucc 4084799, Int.negSucc 2125740,
    Int.ofNat 1905328, Int.ofNat 756492, Int.negSucc 897652, Int.negSucc 548553, Int.ofNat 817116, Int.ofNat 332707, Int.negSucc 731960, Int.ofNat 80899,
    Int.ofNat 492654, Int.negSucc 276888, Int.negSucc 290959, Int.ofNat 236346, Int.ofNat 166289, Int.negSucc 143990, Int.negSucc 104320, Int.ofNat 54327,
    Int.ofNat 59012, Int.negSucc 1071, Int.negSucc 23610, Int.negSucc 9969, Int.ofNat 11630, Int.ofNat 19185, Int.ofNat 3801, Int.negSucc 23532,
    Int.negSucc 26462, Int.ofNat 3463, Int.ofNat 23826, Int.ofNat 14341, Int.negSucc 1688, Int.negSucc 8084, Int.negSucc 6541, Int.negSucc 1900,
    Int.ofNat 1104, Int.ofNat 1543, Int.ofNat 1057, Int.ofNat 406, Int.ofNat 2, Int.negSucc 99, Int.negSucc 100, Int.negSucc 59,
    Int.negSucc 25, Int.negSucc 9, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 370120341761, Int.negSucc 748711669376, Int.ofNat 749757425035, Int.negSucc 690936095294, Int.ofNat 538819026162, Int.negSucc 315740977520, Int.ofNat 93193640768, Int.ofNat 55951653082,
    Int.negSucc 105648930506, Int.ofNat 84337768049, Int.negSucc 41862070604, Int.ofNat 11879198921, Int.negSucc 508134169, Int.negSucc 879476458, Int.ofNat 243957229, Int.negSucc 55861405,
    Int.ofNat 57934211, Int.negSucc 1620154, Int.negSucc 22528083, Int.negSucc 1217121, Int.ofNat 10070754, Int.ofNat 1307641, Int.negSucc 5037907, Int.negSucc 422398,
    Int.ofNat 2230501, Int.ofNat 60240, Int.negSucc 1039118, Int.negSucc 169290, Int.ofNat 910245, Int.ofNat 31389, Int.negSucc 720442, Int.ofNat 282465,
    Int.ofNat 398607, Int.negSucc 382399, Int.negSucc 194173, Int.ofNat 288156, Int.ofNat 103005, Int.negSucc 172832, Int.negSucc 73155, Int.ofNat 72520,
    Int.ofNat 49726, Int.negSucc 10930, Int.negSucc 23582, Int.negSucc 5346, Int.ofNat 14397, Int.ofNat 17799, Int.negSucc 840, Int.negSucc 26660,
    Int.negSucc 23192, Int.ofNat 8977, Int.ofNat 24500, Int.ofNat 11438, Int.negSucc 3749, Int.negSucc 8437, Int.negSucc 5912, Int.negSucc 1152,
    Int.ofNat 1380, Int.ofNat 1515, Int.ofNat 959, Int.ofNat 310, Int.negSucc 36, Int.negSucc 106, Int.negSucc 97, Int.negSucc 53,
    Int.negSucc 22, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6173225644, Int.negSucc 26943828333, Int.ofNat 138901341850, Int.negSucc 292161773187, Int.ofNat 418523320071, Int.negSucc 444911221608, Int.ofNat 351080018834, Int.negSucc 190385357007,
    Int.ofNat 46655070764, Int.ofNat 28970920913, Int.negSucc 41328171344, Int.ofNat 25336173844, Int.negSucc 9468624375, Int.ofNat 2221210807, Int.negSucc 396933167, Int.ofNat 78906420,
    Int.ofNat 26417338, Int.negSucc 20158945, Int.negSucc 14422165, Int.ofNat 7186708, Int.ofNat 7758896, Int.negSucc 2661337, Int.negSucc 4310487, Int.ofNat 1412651,
    Int.ofNat 1900567, Int.negSucc 703033, Int.negSucc 921385, Int.ofNat 254094, Int.ofNat 860625, Int.negSucc 287218, Int.negSucc 610687, Int.ofNat 465213,
    Int.ofNat 245295, Int.negSucc 455338, Int.negSucc 65865, Int.ofNat 314041, Int.ofNat 23101, Int.negSucc 186895, Int.negSucc 33373, Int.ofNat 85124,
    Int.ofNat 36176, Int.negSucc 20048, Int.negSucc 21230, Int.negSucc 571, Int.ofNat 16334, Int.ofNat 16296, Int.negSucc 6656, Int.negSucc 29442,
    Int.negSucc 17738, Int.ofNat 14263, Int.ofNat 23887, Int.ofNat 8446, Int.negSucc 5821, Int.negSucc 8651, Int.negSucc 4952, Int.negSucc 455,
    Int.ofNat 1585, Int.ofNat 1490, Int.ofNat 817, Int.ofNat 220, Int.negSucc 67, Int.negSucc 114, Int.negSucc 89, Int.negSucc 47,
    Int.negSucc 18, Int.negSucc 6, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 277297898396, Int.ofNat 528763683946, Int.negSucc 437835686256, Int.ofNat 266637217160, Int.negSucc 42404066589, Int.negSucc 159238684976, Int.ofNat 262318827281, Int.negSucc 247091181845,
    Int.ofNat 159283588304, Int.negSucc 67032471628, Int.ofNat 11569128844, Int.ofNat 6252639456, Int.negSucc 5608334344, Int.ofNat 2064867940, Int.negSucc 471662683, Int.ofNat 113352754,
    Int.negSucc 7200466, Int.negSucc 22087883, Int.negSucc 2658708, Int.ofNat 10227937, Int.ofNat 2986535, Int.negSucc 4875378, Int.negSucc 2232188, Int.ofNat 2631271,
    Int.ofNat 937631, Int.negSucc 1238296, Int.negSucc 519285, Int.ofNat 604494, Int.ofNat 642887, Int.negSucc 563666, Int.negSucc 393929, Int.ofNat 591699,
    Int.ofNat 39123, Int.negSucc 471213, Int.ofNat 82312, Int.ofNat 299386, Int.negSucc 63723, Int.negSucc 179416, Int.ofNat 10641, Int.ofNat 89253,
    Int.ofNat 19009, Int.negSucc 26507, Int.negSucc 17012, Int.ofNat 3766, Int.ofNat 18244, Int.ofNat 13442, Int.negSucc 13534, Int.negSucc 30255,
    Int.negSucc 10929, Int.ofNat 18754, Int.ofNat 22462, Int.ofNat 5057, Int.negSucc 7817, Int.negSucc 8416, Int.negSucc 3847, Int.ofNat 175,
    Int.ofNat 1756, Int.ofNat 1414, Int.ofNat 657, Int.ofNat 139, Int.negSucc 96, Int.negSucc 118, Int.negSucc 79, Int.negSucc 41,
    Int.negSucc 14, Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 227532211398, Int.ofNat 465003852655, Int.negSucc 482424959457, Int.ofNat 472319367156, Int.negSucc 394639118828, Int.ofNat 241082064383, Int.negSucc 57416992284, Int.negSucc 83177588834,
    Int.ofNat 136222821065, Int.negSucc 114556729839, Int.ofNat 64961385196, Int.negSucc 25567681829, Int.ofNat 6737859183, Int.negSucc 1136189845, Int.ofNat 121170836, Int.ofNat 27265472,
    Int.negSucc 20691056, Int.negSucc 14166505, Int.ofNat 6883421, Int.ofNat 8390949, Int.negSucc 1980356, Int.negSucc 4828607, Int.ofNat 336924, Int.ofNat 2808865,
    Int.negSucc 330555, Int.negSucc 1319417, Int.ofNat 51006, Int.ofNat 769449, Int.ofNat 290393, Int.negSucc 727893, Int.negSucc 90657, Int.ofNat 615186,
    Int.negSucc 189354, Int.negSucc 407205, Int.ofNat 220360, Int.ofNat 239355, Int.negSucc 140482, Int.negSucc 150772, Int.ofNat 52909, Int.ofNat 84368,
    Int.ofNat 567, Int.negSucc 30609, Int.negSucc 11862, Int.ofNat 9699, Int.ofNat 18825, Int.ofNat 7443, Int.negSucc 18989, Int.negSucc 28753,
    Int.negSucc 4256, Int.ofNat 22960, Int.ofNat 20191, Int.ofNat 829, Int.negSucc 9201, Int.negSucc 7665, Int.negSucc 2837, Int.ofNat 831,
    Int.ofNat 1865, Int.ofNat 1250, Int.ofNat 521, Int.ofNat 58, Int.negSucc 121, Int.negSucc 112, Int.negSucc 72, Int.negSucc 34,
    Int.negSucc 10, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 20784560895, Int.negSucc 9172472481, Int.negSucc 92350509014, Int.ofNat 247260348892, Int.negSucc 385422979699, Int.ofNat 416813636501, Int.negSucc 312518291785, Int.ofNat 136553897216,
    Int.ofNat 11112156063, Int.negSucc 75363967094, Int.ofNat 69798538865, Int.negSucc 39094038060, Int.ofNat 14890896337, Int.negSucc 3951997043, Int.ofNat 760267786, Int.negSucc 90711674,
    Int.negSucc 16984619, Int.negSucc 1118387, Int.ofNat 11153620, Int.ofNat 2533746, Int.negSucc 5027872, Int.negSucc 2496158, Int.ofNat 2327363, Int.ofNat 1786897,
    Int.negSucc 1418374, Int.negSucc 838638, Int.ofNat 597839, Int.ofNat 667395, Int.negSucc 117579, Int.negSucc 716144, Int.ofNat 240999, Int.ofNat 510814,
    Int.negSucc 394885, Int.negSucc 266268, Int.ofNat 324458, Int.ofNat 138918, Int.negSucc 196987, Int.negSucc 100691, Int.ofNat 88733, Int.ofNat 68878,
    Int.negSucc 18508, Int.negSucc 30505, Int.negSucc 4198, Int.ofNat 14529, Int.ofNat 16991, Int.ofNat 591, Int.negSucc 23163, Int.negSucc 25528,
    Int.ofNat 2953, Int.ofNat 26263, Int.ofNat 16550, Int.negSucc 3613, Int.negSucc 9819, Int.negSucc 6566, Int.negSucc 1864, Int.ofNat 1460,
    Int.ofNat 1867, Int.ofNat 1033, Int.ofNat 406, Int.negSucc 24, Int.negSucc 137, Int.negSucc 100, Int.negSucc 66, Int.negSucc 25,
    Int.negSucc 8, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc6_p2 : List (List Int) := [
  [
    Int.ofNat 221952500994, Int.negSucc 418314780356, Int.ofNat 322325518145, Int.negSucc 137437041265, Int.negSucc 92227547343, Int.ofNat 266386200183, Int.negSucc 307639973062, Int.ofNat 225795306448,
    Int.negSucc 100082991296, Int.ofNat 7254287632, Int.ofNat 27891111339, Int.negSucc 24975074657, Int.ofNat 12250474549, Int.negSucc 3913405585, Int.ofNat 868524834, Int.negSucc 143218698,
    Int.negSucc 951546, Int.ofNat 9382006, Int.ofNat 7165669, Int.negSucc 3396769, Int.negSucc 4168494, Int.ofNat 507424, Int.ofNat 2607199, Int.ofNat 137470,
    Int.negSucc 1730423, Int.ofNat 24624, Int.ofNat 837258, Int.ofNat 317463, Int.negSucc 434796, Int.negSucc 507144, Int.ofNat 511861, Int.ofNat 274605,
    Int.negSucc 524943, Int.negSucc 59479, Int.ofNat 366742, Int.ofNat 9006, Int.negSucc 218942, Int.negSucc 34051, Int.ofNat 110564, Int.ofNat 42974,
    Int.negSucc 33896, Int.negSucc 25238, Int.ofNat 3840, Int.ofNat 17507, Int.ofNat 13147, Int.negSucc 6418, Int.negSucc 25905, Int.negSucc 20692,
    Int.ofNat 10864, Int.ofNat 27945, Int.ofNat 11233, Int.negSucc 7500, Int.negSucc 9616, Int.negSucc 5354, Int.negSucc 826, Int.ofNat 1975,
    Int.ofNat 1727, Int.ofNat 824, Int.ofNat 289, Int.negSucc 97, Int.negSucc 138, Int.negSucc 89, Int.negSucc 59, Int.negSucc 17,
    Int.negSucc 6, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 202951095776, Int.negSucc 403610902709, Int.ofNat 379448677002, Int.negSucc 302357639130, Int.ofNat 168064615609, Int.negSucc 16351451434, Int.negSucc 94357347092, Int.ofNat 130694528167,
    Int.negSucc 104740996993, Int.ofNat 55999723799, Int.negSucc 17989660099, Int.ofNat 840567378, Int.ofNat 2425552249, Int.negSucc 1324823024, Int.ofNat 376850376, Int.negSucc 85342355,
    Int.ofNat 11474780, Int.ofNat 9031327, Int.negSucc 18636, Int.negSucc 4827464, Int.negSucc 1142451, Int.ofNat 2010727, Int.ofNat 1519177, Int.negSucc 1116129,
    Int.negSucc 1207148, Int.ofNat 797261, Int.ofNat 657246, Int.negSucc 100449, Int.negSucc 546958, Int.negSucc 166190, Int.ofNat 623730, Int.negSucc 42185,
    Int.negSucc 522701, Int.ofNat 166510, Int.ofNat 327325, Int.negSucc 123724, Int.negSucc 199915, Int.ofNat 39309, Int.ofNat 113686, Int.ofNat 10129,
    Int.negSucc 43705, Int.negSucc 15169, Int.ofNat 12789, Int.ofNat 16218, Int.ofNat 7340, Int.negSucc 11148, Int.negSucc 28195, Int.negSucc 14345,
    Int.ofNat 20005, Int.ofNat 26582, Int.ofNat 4459, Int.negSucc 9816, Int.negSucc 8946, Int.negSucc 4146, Int.ofNat 401, Int.ofNat 2212,
    Int.ofNat 1474, Int.ofNat 671, Int.ofNat 142, Int.negSucc 145, Int.negSucc 125, Int.negSucc 84, Int.negSucc 46, Int.negSucc 12,
    Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 62503988739, Int.negSucc 137101380796, Int.ofNat 166415431763, Int.negSucc 192785304203, Int.ofNat 190555966078, Int.negSucc 146521524706, Int.ofNat 73947225234, Int.negSucc 5056101707,
    Int.negSucc 33576865019, Int.ofNat 38622795584, Int.negSucc 25502437007, Int.ofNat 11237004524, Int.negSucc 3257507332, Int.ofNat 572989793, Int.negSucc 55206540, Int.negSucc 8390212,
    Int.ofNat 11172326, Int.ofNat 2585338, Int.negSucc 3618276, Int.negSucc 2910317, Int.ofNat 1251649, Int.ofNat 1889515, Int.ofNat 87871, Int.negSucc 1556179,
    Int.negSucc 219588, Int.ofNat 1150389, Int.ofNat 162467, Int.negSucc 399433, Int.negSucc 427749, Int.ofNat 183092, Int.ofNat 534208, Int.negSucc 348253,
    Int.negSucc 373672, Int.ofNat 358352, Int.ofNat 200830, Int.negSucc 231553, Int.negSucc 132738, Int.ofNat 104049, Int.ofNat 92632, Int.negSucc 24095,
    Int.negSucc 43232, Int.negSucc 788, Int.ofNat 17146, Int.ofNat 12119, Int.ofNat 2817, Int.negSucc 16530, Int.negSucc 29010, Int.negSucc 4459,
    Int.ofNat 27481, Int.ofNat 21781, Int.negSucc 2051, Int.negSucc 10919, Int.negSucc 7937, Int.negSucc 2680, Int.ofNat 1505, Int.ofNat 2171,
    Int.ofNat 1207, Int.ofNat 519, Int.negSucc 4, Int.negSucc 160, Int.negSucc 111, Int.negSucc 79, Int.negSucc 31, Int.negSucc 9,
    Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 70457471496, Int.ofNat 131489597307, Int.negSucc 99590335041, Int.ofNat 43414458472, Int.ofNat 23025910244, Int.negSucc 72601115374, Int.ofNat 85190197298, Int.negSucc 63770371997,
    Int.ofNat 29688081678, Int.negSucc 3888380302, Int.negSucc 6414770331, Int.ofNat 6176022357, Int.negSucc 3032001290, Int.ofNat 941737882, Int.negSucc 204156004, Int.ofNat 34350102,
    Int.ofNat 2385685, Int.negSucc 2194058, Int.negSucc 3433300, Int.negSucc 162164, Int.ofNat 2277677, Int.ofNat 647426, Int.negSucc 1025328, Int.negSucc 1074193,
    Int.ofNat 775229, Int.ofNat 888720, Int.negSucc 413013, Int.negSucc 414642, Int.negSucc 152582, Int.ofNat 403683, Int.ofNat 264086, Int.negSucc 538191,
    Int.negSucc 93038, Int.ofNat 443938, Int.ofNat 2499, Int.negSucc 271012, Int.negSucc 28132, Int.ofNat 137959, Int.ofNat 50878, Int.negSucc 48704,
    Int.negSucc 32538, Int.ofNat 11561, Int.ofNat 18017, Int.ofNat 7915, Int.negSucc 2995, Int.negSucc 22043, Int.negSucc 25535, Int.ofNat 7284,
    Int.ofNat 31248, Int.ofNat 14633, Int.negSucc 7556, Int.negSucc 11074, Int.negSucc 6431, Int.negSucc 1048, Int.ofNat 2246, Int.ofNat 1960,
    Int.ofNat 951, Int.ofNat 343, Int.negSucc 114, Int.negSucc 157, Int.negSucc 100, Int.negSucc 68, Int.negSucc 20, Int.negSucc 6,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 49612503944, Int.ofNat 101963128202, Int.negSucc 108725645339, Int.ofNat 113810939830, Int.negSucc 107631554873, Int.ofNat 83677977430, Int.negSucc 46530006416, Int.ofNat 10538378830,
    Int.ofNat 11190750369, Int.negSucc 16173117174, Int.ofNat 11420077104, Int.negSucc 5287021894, Int.ofNat 1676499206, Int.negSucc 373248649, Int.ofNat 58200207, Int.ofNat 1022763,
    Int.negSucc 1796233, Int.negSucc 2914309, Int.negSucc 1146968, Int.ofNat 1921694, Int.ofNat 1425306, Int.negSucc 896549, Int.negSucc 1024482, Int.negSucc 27225,
    Int.ofNat 1135843, Int.ofNat 146711, Int.negSucc 686698, Int.negSucc 150008, Int.ofNat 98378, Int.ofNat 411805, Int.negSucc 74397, Int.negSucc 518718,
    Int.ofNat 221227, Int.ofNat 369258, Int.negSucc 200343, Int.negSucc 218229, Int.ofNat 81409, Int.ofNat 128479, Int.ofNat 1375, Int.negSucc 58503,
    Int.negSucc 15284, Int.ofNat 21696, Int.ofNat 13975, Int.ofNat 3164, Int.negSucc 8195, Int.negSucc 27381, Int.negSucc 17303, Int.ofNat 19855,
    Int.ofNat 29578, Int.ofNat 6245, Int.negSucc 11093, Int.negSucc 10672, Int.negSucc 4408, Int.ofNat 649, Int.ofNat 2433, Int.ofNat 1698,
    Int.ofNat 723, Int.ofNat 124, Int.negSucc 157, Int.negSucc 147, Int.negSucc 92, Int.negSucc 49, Int.negSucc 14, Int.negSucc 3,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2663514300, Int.ofNat 8524255481, Int.negSucc 17534095557, Int.ofNat 31228278167, Int.negSucc 47820353406, Int.ofNat 62869870435, Int.negSucc 69354281393, Int.ofNat 62608038390,
    Int.negSucc 45274182749, Int.ofNat 25704180589, Int.negSucc 11226063386, Int.ofNat 3719094961, Int.negSucc 947087836, Int.ofNat 189809012, Int.negSucc 23798181, Int.ofNat 2605565,
    Int.negSucc 3563858, Int.negSucc 1048766, Int.ofNat 1102645, Int.ofNat 1902497, Int.negSucc 427728, Int.negSucc 1239158, Int.negSucc 125440, Int.ofNat 606530,
    Int.ofNat 759555, Int.negSucc 514917, Int.negSucc 510024, Int.ofNat 160861, Int.ofNat 184981, Int.ofNat 258570, Int.negSucc 333777, Int.negSucc 300540,
    Int.ofNat 444262, Int.ofNat 145170, Int.negSucc 324826, Int.negSucc 81105, Int.ofNat 151081, Int.ofNat 79429, Int.negSucc 39751, Int.negSucc 51393,
    Int.ofNat 5027, Int.ofNat 24116, Int.ofNat 8350, Int.negSucc 702, Int.negSucc 16031, Int.negSucc 28125, Int.negSucc 4110, Int.ofNat 28251,
    Int.ofNat 24007, Int.negSucc 1733, Int.negSucc 13555, Int.negSucc 9026, Int.negSucc 1961, Int.ofNat 1751, Int.ofNat 2372, Int.ofNat 1415,
    Int.ofNat 436, Int.negSucc 33, Int.negSucc 167, Int.negSucc 140, Int.negSucc 75, Int.negSucc 34, Int.negSucc 10, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 23594312016, Int.negSucc 52158662750, Int.ofNat 68846208436, Int.negSucc 92968610783, Int.ofNat 104279275610, Int.negSucc 81066488120, Int.ofNat 25955869964, Int.ofNat 31590425113,
    Int.negSucc 61660381003, Int.ofNat 58324882673, Int.negSucc 37490023835, Int.ofNat 17481591680, Int.negSucc 5994076851, Int.ofNat 1507173287, Int.negSucc 268286564, Int.ofNat 27310218,
    Int.negSucc 2666721, Int.ofNat 1341712, Int.ofNat 1492870, Int.ofNat 249901, Int.negSucc 1403150, Int.negSucc 363116, Int.ofNat 548126, Int.ofNat 584584,
    Int.ofNat 154188, Int.negSucc 787371, Int.negSucc 78088, Int.ofNat 313420, Int.ofNat 123974, Int.ofNat 50000, Int.negSucc 427091, Int.ofNat 32786,
    Int.ofNat 468051, Int.negSucc 146262, Int.negSucc 298487, Int.ofNat 82946, Int.ofNat 148217, Int.ofNat 13056, Int.negSucc 57594, Int.negSucc 32054,
    Int.ofNat 19984, Int.ofNat 22559, Int.ofNat 1762, Int.negSucc 7645, Int.negSucc 21003, Int.negSucc 22744, Int.ofNat 8907, Int.ofNat 32625,
    Int.ofNat 15794, Int.negSucc 9658, Int.negSucc 13886, Int.negSucc 6057, Int.ofNat 8, Int.ofNat 2384, Int.ofNat 2209, Int.ofNat 1001,
    Int.ofNat 188, Int.negSucc 120, Int.negSucc 179, Int.negSucc 118, Int.negSucc 58, Int.negSucc 23, Int.negSucc 4, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 49404979419, Int.ofNat 82939334996, Int.negSucc 24451884547, Int.negSucc 81274493253, Int.ofNat 193516670994, Int.negSucc 243622227382, Int.ofNat 198240614018, Int.negSucc 92554868632,
    Int.negSucc 4657304235, Int.ofNat 50294116540, Int.negSucc 48758795837, Int.ofNat 28569931326, Int.negSucc 11570584742, Int.ofNat 3325222372, Int.negSucc 676404834, Int.ofNat 88511156,
    Int.negSucc 3546798, Int.ofNat 1592660, Int.negSucc 104624, Int.negSucc 1033617, Int.negSucc 886656, Int.ofNat 635409, Int.ofNat 577722, Int.ofNat 225860,
    Int.negSucc 376453, Int.negSucc 618982, Int.ofNat 379744, Int.ofNat 227358, Int.negSucc 16294, Int.negSucc 116121, Int.negSucc 315014, Int.ofNat 324785,
    Int.ofNat 264486, Int.negSucc 358643, Int.negSucc 124176, Int.ofNat 189544, Int.ofNat 76792, Int.negSucc 34712, Int.negSucc 52753, Int.negSucc 11060,
    Int.ofNat 31252, Int.ofNat 14614, Int.negSucc 6283, Int.negSucc 12603, Int.negSucc 23697, Int.negSucc 12466, Int.ofNat 21433, Int.ofNat 30950,
    Int.ofNat 5642, Int.negSucc 15540, Int.negSucc 12228, Int.negSucc 2393, Int.ofNat 1348, Int.ofNat 2484, Int.ofNat 2022, Int.ofNat 516,
    Int.negSucc 20, Int.negSucc 124, Int.negSucc 199, Int.negSucc 85, Int.negSucc 38, Int.negSucc 20, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p3 : List (List Int) := [
  [
    Int.negSucc 117837879450, Int.ofNat 224694621398, Int.negSucc 176272034417, Int.ofNat 70705435796, Int.ofNat 71404982508, Int.negSucc 187549270694, Int.ofNat 222479341187, Int.negSucc 174471010444,
    Int.ofNat 90654981771, Int.negSucc 22723787743, Int.negSucc 8491373482, Int.ofNat 12439528221, Int.negSucc 6978913235, Int.ofNat 2432768042, Int.negSucc 572376426, Int.ofNat 90776748,
    Int.negSucc 4369766, Int.negSucc 371980, Int.negSucc 1311975, Int.negSucc 774124, Int.ofNat 174697, Int.ofNat 947082, Int.ofNat 118949, Int.negSucc 183873,
    Int.negSucc 547721, Int.negSucc 100528, Int.ofNat 553095, Int.negSucc 67848, Int.negSucc 92394, Int.negSucc 151465, Int.negSucc 83124, Int.ofNat 420532,
    Int.negSucc 61572, Int.negSucc 367842, Int.ofNat 102312, Int.ofNat 178044, Int.negSucc 8787, Int.negSucc 49367, Int.negSucc 38702, Int.ofNat 11676,
    Int.ofNat 33892, Int.ofNat 2103, Int.negSucc 13525, Int.negSucc 16295, Int.negSucc 20061, Int.negSucc 293, Int.ofNat 29733, Int.ofNat 25566,
    Int.negSucc 6227, Int.negSucc 18729, Int.negSucc 7469, Int.ofNat 389, Int.ofNat 1756, Int.ofNat 2729, Int.ofNat 1495, Int.ofNat 32,
    Int.negSucc 37, Int.negSucc 172, Int.negSucc 190, Int.negSucc 40, Int.negSucc 37, Int.negSucc 10, Int.ofNat 5, Int.negSucc 3,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 62962052984, Int.ofNat 131389468308, Int.negSucc 143175043801, Int.ofNat 145693187255, Int.negSucc 117460469852, Int.ofNat 51180384562, Int.ofNat 30796133584, Int.negSucc 89763176257,
    Int.ofNat 102694338360, Int.negSucc 78379565319, Int.ofNat 43269284877, Int.negSucc 17415449545, Int.ofNat 5002675764, Int.negSucc 986462723, Int.ofNat 118894064, Int.ofNat 322259,
    Int.negSucc 907015, Int.negSucc 1727098, Int.negSucc 811922, Int.ofNat 108129, Int.ofNat 729311, Int.ofNat 536294, Int.negSucc 408724, Int.negSucc 291691,
    Int.negSucc 313175, Int.ofNat 343809, Int.ofNat 312905, Int.negSucc 294412, Int.negSucc 13735, Int.negSucc 117914, Int.ofNat 125913, Int.ofNat 292509,
    Int.negSucc 320666, Int.negSucc 172980, Int.ofNat 244434, Int.ofNat 69791, Int.negSucc 60056, Int.negSucc 36050, Int.negSucc 21165, Int.ofNat 28770,
    Int.ofNat 28171, Int.negSucc 14072, Int.negSucc 17576, Int.negSucc 13336, Int.negSucc 15514, Int.ofNat 11698, Int.ofNat 36367, Int.ofNat 13383,
    Int.negSucc 18055, Int.negSucc 15709, Int.negSucc 2230, Int.ofNat 1284, Int.ofNat 2408, Int.ofNat 2631, Int.ofNat 624, Int.negSucc 109,
    Int.negSucc 57, Int.negSucc 242, Int.negSucc 115, Int.negSucc 28, Int.negSucc 33, Int.ofNat 3, Int.ofNat 0, Int.negSucc 1,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 18275894531, Int.negSucc 19925436545, Int.negSucc 36393547355, Int.ofNat 128368817981, Int.negSucc 212246756406, Int.ofNat 227725795090, Int.negSucc 156459470839, Int.ofNat 43799791731,
    Int.ofNat 43375744039, Int.negSucc 72454866450, Int.ofNat 57592157873, Int.negSucc 30624050051, Int.ofNat 11561587209, Int.negSucc 3122721582, Int.ofNat 597428320, Int.negSucc 71820553,
    Int.ofNat 1681547, Int.negSucc 1499634, Int.ofNat 440722, Int.ofNat 672696, Int.ofNat 661641, Int.negSucc 191083, Int.negSucc 586380, Int.negSucc 75718,
    Int.negSucc 116, Int.ofNat 449919, Int.negSucc 68973, Int.negSucc 269736, Int.ofNat 86259, Int.negSucc 76809, Int.ofNat 241201, Int.ofNat 32914,
    Int.negSucc 381238, Int.ofNat 105364, Int.ofNat 224858, Int.negSucc 64477, Int.negSucc 44312, Int.negSucc 16171, Int.negSucc 11982, Int.ofNat 42497,
    Int.ofNat 11558, Int.negSucc 27009, Int.negSucc 13540, Int.negSucc 12496, Int.negSucc 7399, Int.ofNat 26404, Int.ofNat 33385, Int.negSucc 3472,
    Int.negSucc 23571, Int.negSucc 9037, Int.ofNat 1557, Int.ofNat 1407, Int.ofNat 2903, Int.ofNat 2106, Int.negSucc 164, Int.negSucc 72,
    Int.negSucc 89, Int.negSucc 280, Int.negSucc 30, Int.negSucc 32, Int.negSucc 25, Int.ofNat 14, Int.negSucc 5, Int.ofNat 1,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 156917505630, Int.negSucc 295844096306, Int.ofNat 220519832602, Int.negSucc 65087762795, Int.negSucc 130147971017, Int.ofNat 269634046819, Int.negSucc 283611106643, Int.ofNat 189246643803,
    Int.negSucc 66616013411, Int.negSucc 14488111984, Int.ofNat 38170782019, Int.negSucc 28555472992, Int.ofNat 13268453507, Int.negSucc 4204478476, Int.ofNat 926580783, Int.negSucc 138132443,
    Int.ofNat 7570397, Int.ofNat 488765, Int.ofNat 1399741, Int.ofNat 471893, Int.ofNat 20192, Int.negSucc 716334, Int.negSucc 236882, Int.ofNat 199549,
    Int.ofNat 154121, Int.ofNat 271623, Int.negSucc 333653, Int.negSucc 70695, Int.ofNat 119884, Int.negSucc 18704, Int.ofNat 211142, Int.negSucc 223487,
    Int.negSucc 203585, Int.ofNat 294495, Int.ofNat 56704, Int.negSucc 115531, Int.ofNat 5482, Int.negSucc 22110, Int.ofNat 8312, Int.ofNat 46836,
    Int.negSucc 15108, Int.negSucc 30570, Int.negSucc 6741, Int.negSucc 9516, Int.ofNat 4380, Int.ofNat 36490, Int.ofNat 21611, Int.negSucc 20490,
    Int.negSucc 21314, Int.negSucc 440, Int.ofNat 2331, Int.ofNat 1399, Int.ofNat 3485, Int.ofNat 884, Int.negSucc 572, Int.ofNat 140,
    Int.negSucc 250, Int.negSucc 220, Int.ofNat 36, Int.negSucc 57, Int.negSucc 1, Int.ofNat 13, Int.negSucc 9, Int.ofNat 5,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 93853861681, Int.negSucc 189094978219, Int.ofNat 183105109985, Int.negSucc 148721423105, Int.ofNat 75945351415, Int.ofNat 17823540493, Int.negSucc 94788985726, Int.ofNat 124445854506,
    Int.negSucc 106149197809, Int.ofNat 65007824552, Int.negSucc 28388231964, Int.ofNat 8085175341, Int.negSucc 1006850442, Int.negSucc 224773034, Int.ofNat 139639362, Int.negSucc 37193067,
    Int.ofNat 3859291, Int.ofNat 1507341, Int.ofNat 815401, Int.negSucc 224000, Int.negSucc 411500, Int.negSucc 528278, Int.ofNat 272354, Int.ofNat 193146,
    Int.ofNat 111842, Int.ofNat 3067, Int.negSucc 335804, Int.ofNat 168511, Int.ofNat 59964, Int.ofNat 8184, Int.ofNat 59978, Int.negSucc 289047,
    Int.ofNat 83247, Int.ofNat 257220, Int.negSucc 113338, Int.negSucc 66166, Int.ofNat 26771, Int.negSucc 25277, Int.ofNat 35956, Int.ofNat 26923,
    Int.negSucc 41770, Int.negSucc 18334, Int.ofNat 3272, Int.negSucc 11738, Int.ofNat 19890, Int.ofNat 42944, Int.negSucc 2917, Int.negSucc 31158,
    Int.negSucc 8499, Int.ofNat 3795, Int.ofNat 592, Int.ofNat 3286, Int.ofNat 2684, Int.negSucc 592, Int.negSucc 86, Int.ofNat 20,
    Int.negSucc 394, Int.negSucc 12, Int.negSucc 13, Int.negSucc 50, Int.ofNat 26, Int.negSucc 5, Int.negSucc 1, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 11355697392, Int.negSucc 33892138192, Int.ofNat 68927453138, Int.negSucc 120004627699, Int.ofNat 156975688573, Int.negSucc 145684857030, Int.ofNat 83010973687, Int.negSucc 4328603542,
    Int.negSucc 47912373182, Int.ofNat 58392205361, Int.negSucc 41809038398, Int.ofNat 20792406838, Int.negSucc 7407615039, Int.ofNat 1886604948, Int.negSucc 338073439, Int.ofNat 36026955,
    Int.ofNat 166030, Int.ofNat 1145210, Int.negSucc 195087, Int.negSucc 558766, Int.negSucc 362201, Int.negSucc 44300, Int.ofNat 442124, Int.negSucc 10320,
    Int.ofNat 48693, Int.negSucc 173727, Int.negSucc 126436, Int.ofNat 265138, Int.negSucc 78385, Int.ofNat 21367, Int.negSucc 57814, Int.negSucc 169072,
    Int.ofNat 255410, Int.ofNat 69152, Int.negSucc 176644, Int.ofNat 30881, Int.ofNat 13022, Int.negSucc 26342, Int.ofNat 56396, Int.negSucc 8570,
    Int.negSucc 48941, Int.ofNat 4111, Int.negSucc 3731, Int.negSucc 3026, Int.ofNat 42834, Int.ofNat 24337, Int.negSucc 27827, Int.negSucc 23148,
    Int.ofNat 2014, Int.ofNat 2843, Int.ofNat 1389, Int.ofNat 3903, Int.ofNat 803, Int.negSucc 811, Int.ofNat 196, Int.negSucc 251,
    Int.negSucc 268, Int.ofNat 64, Int.negSucc 63, Int.negSucc 6, Int.ofNat 21, Int.negSucc 13, Int.ofNat 6, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 98606193550, Int.ofNat 182817262907, Int.negSucc 125736839493, Int.ofNat 13729885315, Int.ofNat 119535178570, Int.negSucc 204548189276, Int.ofNat 196689219265, Int.negSucc 116605918906,
    Int.ofNat 26243316700, Int.ofNat 26581866445, Int.negSucc 36161168636, Int.ofNat 23926533359, Int.negSucc 10458636390, Int.ofNat 3180953592, Int.negSucc 678437100, Int.ofNat 97387833,
    Int.negSucc 4932394, Int.negSucc 116486, Int.negSucc 964403, Int.negSucc 393950, Int.negSucc 12091, Int.ofNat 334121, Int.ofNat 256690, Int.negSucc 173235,
    Int.ofNat 5579, Int.negSucc 200470, Int.ofNat 125168, Int.ofNat 149534, Int.negSucc 169954, Int.ofNat 71091, Int.negSucc 123979, Int.ofNat 15463,
    Int.ofNat 257146, Int.negSucc 143691, Int.negSucc 92875, Int.ofNat 95070, Int.negSucc 51739, Int.ofNat 12080, Int.ofNat 59722, Int.negSucc 53187,
    Int.negSucc 33631, Int.ofNat 14445, Int.negSucc 3142, Int.ofNat 18874, Int.ofNat 40834, Int.negSucc 3445, Int.negSucc 35706, Int.negSucc 10149,
    Int.ofNat 8189, Int.ofNat 1132, Int.ofNat 1902, Int.ofNat 3686, Int.negSucc 776, Int.negSucc 688, Int.ofNat 419, Int.negSucc 465,
    Int.negSucc 128, Int.ofNat 104, Int.negSucc 96, Int.ofNat 25, Int.ofNat 11, Int.negSucc 14, Int.ofNat 9, Int.negSucc 3,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 112103736613, Int.ofNat 220728425239, Int.negSucc 196748659630, Int.ofNat 130607919461, Int.negSucc 26825001210, Int.negSucc 75399295750, Int.ofNat 131069775983, Int.negSucc 125405173520,
    Int.ofNat 81015252193, Int.negSucc 33752377309, Int.ofNat 5296810110, Int.ofNat 3869196460, Int.negSucc 3487527378, Int.ofNat 1453026015, Int.negSucc 378993391, Int.ofNat 67490733,
    Int.negSucc 5741255, Int.negSucc 1105155, Int.negSucc 787433, Int.ofNat 165700, Int.ofNat 277968, Int.ofNat 318571, Int.negSucc 71017, Int.negSucc 182192,
    Int.ofNat 167, Int.negSucc 81004, Int.ofNat 219087, Int.negSucc 70989, Int.negSucc 97261, Int.ofNat 70171, Int.negSucc 113160, Int.ofNat 183361,
    Int.ofNat 66861, Int.negSucc 209231, Int.ofNat 55662, Int.ofNat 37633, Int.negSucc 57713, Int.ofNat 69503, Int.ofNat 3559, Int.negSucc 78753,
    Int.ofNat 4877, Int.ofNat 24185, Int.negSucc 6779, Int.ofNat 33821, Int.ofNat 31070, Int.negSucc 35054, Int.negSucc 29913, Int.ofNat 9932,
    Int.ofNat 4631, Int.negSucc 1336, Int.ofNat 5452, Int.ofNat 783, Int.negSucc 1879, Int.ofNat 712, Int.negSucc 224, Int.negSucc 496,
    Int.ofNat 219, Int.negSucc 84, Int.negSucc 40, Int.ofNat 55, Int.negSucc 26, Int.ofNat 5, Int.ofNat 3, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p4 : List (List Int) := [
  [
    Int.ofNat 5264993003, Int.negSucc 1754589054, Int.negSucc 27057885064, Int.ofNat 71964099979, Int.negSucc 109273088947, Int.ofNat 109240841327, Int.negSucc 65985050268, Int.ofNat 6048362547,
    Int.ofNat 35906176675, Int.negSucc 45672953788, Int.ofNat 33481421326, Int.negSucc 17009545396, Int.ofNat 6205925771, Int.negSucc 1625822518, Int.ofNat 301271860, Int.negSucc 34647005,
    Int.ofNat 474477, Int.negSucc 572674, Int.ofNat 42968, Int.ofNat 467231, Int.ofNat 127934, Int.ofNat 55678, Int.negSucc 223942, Int.negSucc 50448,
    Int.ofNat 40094, Int.ofNat 19872, Int.ofNat 111390, Int.negSucc 158952, Int.ofNat 23054, Int.ofNat 26889, Int.negSucc 8461, Int.ofNat 164079,
    Int.negSucc 117065, Int.negSucc 107589, Int.ofNat 113123, Int.negSucc 26296, Int.negSucc 12612, Int.ofNat 65538, Int.negSucc 64314, Int.negSucc 47546,
    Int.ofNat 47092, Int.negSucc 2569, Int.ofNat 6316, Int.ofNat 53853, Int.negSucc 14074, Int.negSucc 48681, Int.ofNat 1251, Int.ofNat 11645,
    Int.negSucc 2634, Int.ofNat 4034, Int.ofNat 3649, Int.negSucc 2245, Int.negSucc 51, Int.ofNat 456, Int.negSucc 743, Int.ofNat 58,
    Int.ofNat 86, Int.negSucc 138, Int.ofNat 64, Int.ofNat 0, Int.negSucc 17, Int.ofNat 14, Int.negSucc 5, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 36465785607, Int.negSucc 66104176566, Int.ofNat 40016341597, Int.ofNat 9646057927, Int.negSucc 67293026501, Int.ofNat 102305925024, Int.negSucc 95610087177, Int.ofNat 57072482536,
    Int.negSucc 14631936496, Int.negSucc 10333792878, Int.ofNat 15400452084, Int.negSucc 10339806996, Int.ofNat 4522980864, Int.negSucc 1368252079, Int.ofNat 289740092, Int.negSucc 41145568,
    Int.ofNat 1756616, Int.ofNat 23606, Int.ofNat 441022, Int.ofNat 321855, Int.negSucc 94965, Int.negSucc 61951, Int.negSucc 204999, Int.ofNat 93877,
    Int.ofNat 28397, Int.ofNat 19546, Int.ofNat 16847, Int.negSucc 132381, Int.ofNat 106194, Int.ofNat 3797, Int.ofNat 33341, Int.ofNat 63622,
    Int.negSucc 181697, Int.ofNat 36074, Int.ofNat 100858, Int.negSucc 89685, Int.ofNat 45471, Int.ofNat 27323, Int.negSucc 98959, Int.ofNat 14114,
    Int.ofNat 38830, Int.negSucc 7533, Int.ofNat 41151, Int.ofNat 15362, Int.negSucc 47141, Int.negSucc 19731, Int.ofNat 13182, Int.ofNat 4046,
    Int.ofNat 242, Int.ofNat 4094, Int.ofNat 341, Int.negSucc 1528, Int.ofNat 305, Int.negSucc 55, Int.negSucc 437, Int.ofNat 116,
    Int.negSucc 3, Int.negSucc 62, Int.ofNat 51, Int.negSucc 14, Int.negSucc 3, Int.ofNat 8, Int.negSucc 5, Int.ofNat 2,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 89190272553, Int.negSucc 174076843183, Int.ofNat 150292208971, Int.negSucc 91458921569, Int.ofNat 6261389762, Int.ofNat 69439461596, Int.negSucc 101325251644, Int.ofNat 85010234156,
    Int.negSucc 45087624493, Int.ofNat 10579160419, Int.ofNat 5621986571, Int.negSucc 7471224752, Int.ofNat 4221689295, Int.negSucc 1502891101, Int.ofNat 359972348, Int.negSucc 59417165,
    Int.ofNat 4817297, Int.ofNat 670766, Int.ofNat 545480, Int.negSucc 80695, Int.negSucc 227182, Int.negSucc 99106, Int.negSucc 73034, Int.ofNat 184959,
    Int.negSucc 61315, Int.ofNat 35381, Int.negSucc 57151, Int.negSucc 35977, Int.ofNat 144716, Int.negSucc 63957, Int.ofNat 63228, Int.negSucc 62117,
    Int.negSucc 117312, Int.ofNat 160852, Int.negSucc 34037, Int.negSucc 58665, Int.ofNat 101258, Int.negSucc 72102, Int.negSucc 72985, Int.ofNat 68740,
    Int.ofNat 26860, Int.ofNat 1683, Int.ofNat 25853, Int.negSucc 17139, Int.negSucc 41525, Int.negSucc 111, Int.ofNat 17641, Int.negSucc 683,
    Int.negSucc 429, Int.ofNat 4765, Int.negSucc 1733, Int.negSucc 1474, Int.ofNat 1176, Int.negSucc 589, Int.negSucc 331, Int.ofNat 329,
    Int.negSucc 153, Int.negSucc 2, Int.ofNat 56, Int.negSucc 38, Int.ofNat 13, Int.ofNat 0, Int.negSucc 3, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4181864998, Int.ofNat 2614858653, Int.ofNat 16124882500, Int.negSucc 45182768576, Int.ofNat 69400516317, Int.negSucc 69838345036, Int.ofNat 42690084912, Int.negSucc 4721831339,
    Int.negSucc 22064061460, Int.ofNat 28533599035, Int.negSucc 21033909112, Int.ofNat 10716362872, Int.negSucc 3913919077, Int.ofNat 1024036513, Int.negSucc 189119750, Int.ofNat 21680361,
    Int.negSucc 90441, Int.ofNat 217639, Int.negSucc 10543, Int.negSucc 348522, Int.negSucc 35549, Int.negSucc 5897, Int.ofNat 67127, Int.ofNat 79702,
    Int.negSucc 107620, Int.ofNat 57701, Int.negSucc 61970, Int.ofNat 87033, Int.ofNat 33231, Int.negSucc 64790, Int.ofNat 31958, Int.negSucc 112747,
    Int.ofNat 62397, Int.ofNat 78132, Int.negSucc 98775, Int.ofNat 60892, Int.ofNat 12416, Int.negSucc 128018, Int.ofNat 34865, Int.ofNat 94959,
    Int.negSucc 22782, Int.negSucc 2284, Int.ofNat 29728, Int.negSucc 47417, Int.negSucc 31761, Int.ofNat 32767, Int.ofNat 6012, Int.negSucc 10520,
    Int.ofNat 9282, Int.ofNat 734, Int.negSucc 5110, Int.ofNat 2507, Int.ofNat 47, Int.negSucc 1414, Int.ofNat 793, Int.negSucc 85,
    Int.negSucc 236, Int.ofNat 207, Int.negSucc 70, Int.negSucc 10, Int.ofNat 28, Int.negSucc 18, Int.ofNat 6, Int.negSucc 0,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 31550274012, Int.ofNat 60339363600, Int.negSucc 47671407897, Int.ofNat 19681829149, Int.ofNat 17532793928, Int.negSucc 46654015901, Int.ofNat 53491547913, Int.negSucc 39148203092,
    Int.ofNat 17237326944, Int.negSucc 1105403700, Int.negSucc 4978904347, Int.ofNat 4463223672, Int.negSucc 2234759176, Int.ofNat 742029483, Int.negSucc 169255293, Int.ofNat 26350699,
    Int.negSucc 1712332, Int.negSucc 270748, Int.negSucc 129885, Int.negSucc 190914, Int.ofNat 162976, Int.negSucc 31284, Int.ofNat 70465, Int.negSucc 13895,
    Int.negSucc 60600, Int.ofNat 85547, Int.negSucc 37487, Int.ofNat 56984, Int.negSucc 29993, Int.negSucc 53032, Int.ofNat 8065, Int.negSucc 18554,
    Int.ofNat 65212, Int.negSucc 7048, Int.negSucc 33734, Int.ofNat 44385, Int.negSucc 83011, Int.negSucc 46785, Int.ofNat 131099, Int.ofNat 10307,
    Int.negSucc 52604, Int.ofNat 53466, Int.negSucc 24966, Int.negSucc 64954, Int.ofNat 33554, Int.ofNat 20137, Int.negSucc 17530, Int.ofNat 8777,
    Int.ofNat 4493, Int.negSucc 7119, Int.ofNat 2289, Int.ofNat 955, Int.negSucc 1989, Int.ofNat 775, Int.ofNat 121, Int.negSucc 385,
    Int.ofNat 234, Int.negSucc 34, Int.negSucc 45, Int.ofNat 42, Int.negSucc 17, Int.ofNat 1, Int.ofNat 2, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17136800126, Int.ofNat 32692793135, Int.negSucc 25957041570, Int.ofNat 11856060725, Int.ofNat 6131940022, Int.negSucc 19476971552, Int.ofNat 21849166771, Int.negSucc 14598396616,
    Int.ofNat 4656858447, Int.ofNat 1894444156, Int.negSucc 3641088904, Int.ofNat 2630058131, Int.negSucc 1211627406, Int.ofNat 383483383, Int.negSucc 84587305, Int.ofNat 12870589,
    Int.negSucc 913239, Int.negSucc 54253, Int.negSucc 135100, Int.negSucc 83708, Int.ofNat 154455, Int.negSucc 104579, Int.ofNat 163250, Int.negSucc 97622,
    Int.ofNat 25651, Int.ofNat 65469, Int.negSucc 113209, Int.ofNat 106638, Int.negSucc 100934, Int.negSucc 11589, Int.ofNat 70372, Int.negSucc 60136,
    Int.ofNat 79370, Int.negSucc 27242, Int.negSucc 42966, Int.ofNat 13828, Int.negSucc 82237, Int.ofNat 80466, Int.ofNat 85103, Int.negSucc 71009,
    Int.ofNat 22904, Int.ofNat 10378, Int.negSucc 71566, Int.ofNat 12844, Int.ofNat 31526, Int.negSucc 12428, Int.ofNat 3000, Int.ofNat 5529,
    Int.negSucc 5153, Int.ofNat 937, Int.ofNat 844, Int.negSucc 1424, Int.ofNat 427, Int.ofNat 89, Int.negSucc 244, Int.ofNat 145,
    Int.negSucc 18, Int.negSucc 25, Int.ofNat 23, Int.negSucc 9, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 47912672519, Int.ofNat 94716428999, Int.negSucc 85496751586, Int.ofNat 58841423679, Int.negSucc 16784022955, Int.negSucc 24211899848, Int.ofNat 46031453369, Int.negSucc 43590481351,
    Int.ofNat 26691613102, Int.negSucc 9508489104, Int.negSucc 86669438, Int.ofNat 2509780322, Int.negSucc 1728808045, Int.ofNat 673073271, Int.negSucc 170437596, Int.ofNat 29659873,
    Int.negSucc 2925156, Int.negSucc 254171, Int.negSucc 320263, Int.ofNat 223840, Int.ofNat 65694, Int.ofNat 25901, Int.ofNat 105821, Int.negSucc 209286,
    Int.ofNat 175943, Int.negSucc 132803, Int.ofNat 28331, Int.ofNat 67281, Int.negSucc 169512, Int.ofNat 163526, Int.negSucc 63757, Int.ofNat 595,
    Int.ofNat 91946, Int.negSucc 138987, Int.ofNat 19675, Int.negSucc 8999, Int.negSucc 7920, Int.ofNat 119717, Int.negSucc 21990, Int.negSucc 41501,
    Int.ofNat 18919, Int.negSucc 33551, Int.negSucc 17581, Int.ofNat 21249, Int.ofNat 10992, Int.negSucc 1668, Int.negSucc 3691, Int.ofNat 2311,
    Int.ofNat 1197, Int.negSucc 2799, Int.ofNat 676, Int.ofNat 619, Int.negSucc 964, Int.ofNat 381, Int.ofNat 116, Int.negSucc 232,
    Int.ofNat 141, Int.negSucc 25, Int.negSucc 27, Int.ofNat 29, Int.negSucc 14, Int.ofNat 3, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 48145805434, Int.negSucc 89933585073, Int.ofNat 63954534368, Int.negSucc 12080090456, Int.negSucc 49766954636, Int.ofNat 88605008980, Int.negSucc 83863921890, Int.ofNat 46238620855,
    Int.negSucc 5306476498, Int.negSucc 17095595710, Int.ofNat 19372900795, Int.negSucc 12213213204, Int.ofNat 5229192469, Int.negSucc 1576150839, Int.ofNat 334405335, Int.negSucc 47893082,
    Int.ofNat 2792331, Int.ofNat 195972, Int.ofNat 178960, Int.ofNat 307973, Int.negSucc 203187, Int.ofNat 109704, Int.negSucc 168406, Int.ofNat 27711,
    Int.ofNat 88461, Int.negSucc 157505, Int.ofNat 176183, Int.negSucc 153738, Int.ofNat 55294, Int.ofNat 96805, Int.negSucc 125754, Int.ofNat 118986,
    Int.negSucc 92799, Int.negSucc 83219, Int.ofNat 86956, Int.negSucc 20671, Int.ofNat 61155, Int.ofNat 58189, Int.negSucc 73683, Int.negSucc 28643,
    Int.ofNat 30827, Int.negSucc 26046, Int.negSucc 23383, Int.ofNat 43902, Int.ofNat 8576, Int.negSucc 28323, Int.ofNat 11299, Int.ofNat 8572,
    Int.negSucc 11687, Int.ofNat 2724, Int.ofNat 3277, Int.negSucc 3623, Int.ofNat 1007, Int.ofNat 769, Int.negSucc 930, Int.ofNat 386,
    Int.ofNat 56, Int.negSucc 171, Int.ofNat 108, Int.negSucc 26, Int.negSucc 11, Int.ofNat 15, Int.negSucc 8, Int.ofNat 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p5 : List (List Int) := [
  [
    Int.ofNat 28559349452, Int.negSucc 57608878577, Int.ofNat 55813667649, Int.negSucc 45325731772, Int.ofNat 23776807599, Int.ofNat 2910952021, Int.negSucc 23803240896, Int.ofNat 31170999711,
    Int.negSucc 25869970906, Int.ofNat 15151555442, Int.negSucc 6105997996, Int.ofNat 1405549014, Int.ofNat 29225626, Int.negSucc 150690289, Int.ofNat 57390825, Int.negSucc 12972992,
    Int.ofNat 1670039, Int.ofNat 229295, Int.ofNat 198685, Int.negSucc 107253, Int.negSucc 121338, Int.ofNat 38598, Int.negSucc 122777, Int.ofNat 163489,
    Int.negSucc 106034, Int.ofNat 44130, Int.ofNat 41840, Int.negSucc 89282, Int.ofNat 147856, Int.negSucc 81560, Int.negSucc 26646, Int.ofNat 35008,
    Int.negSucc 130966, Int.ofNat 60752, Int.ofNat 82367, Int.negSucc 32650, Int.ofNat 72167, Int.negSucc 18183, Int.negSucc 109364, Int.ofNat 64850,
    Int.ofNat 13199, Int.negSucc 86210, Int.ofNat 63094, Int.ofNat 39588, Int.negSucc 61513, Int.ofNat 15402, Int.ofNat 24081, Int.negSucc 24081,
    Int.ofNat 3417, Int.ofNat 8550, Int.negSucc 7577, Int.ofNat 1443, Int.ofNat 2112, Int.negSucc 2064, Int.ofNat 680, Int.ofNat 270,
    Int.negSucc 435, Int.ofNat 230, Int.negSucc 32, Int.negSucc 45, Int.ofNat 42, Int.negSucc 19, Int.ofNat 4, Int.ofNat 1,
    Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 11858731865, Int.ofNat 22061486535, Int.negSucc 14933252568, Int.ofNat 41952839, Int.ofNat 18517252475, Int.negSucc 31141275538, Int.ofNat 31002127841, Int.negSucc 20168529354,
    Int.ofNat 6972589867, Int.ofNat 1540968980, Int.negSucc 3964687777, Int.ofNat 2941335238, Int.negSucc 1359197666, Int.ofNat 429463786, Int.negSucc 94389972, Int.ofNat 13974750,
    Int.negSucc 827838, Int.negSucc 84796, Int.negSucc 46624, Int.negSucc 113415, Int.ofNat 30956, Int.negSucc 5117, Int.ofNat 6486, Int.ofNat 61514,
    Int.negSucc 58712, Int.ofNat 79755, Int.negSucc 20068, Int.negSucc 17215, Int.ofNat 59723, Int.negSucc 129360, Int.ofNat 29090, Int.negSucc 2634,
    Int.negSucc 67509, Int.ofNat 167640, Int.negSucc 25069, Int.negSucc 30701, Int.ofNat 81777, Int.negSucc 142516, Int.ofNat 20795, Int.ofNat 87652,
    Int.negSucc 124925, Int.ofNat 43852, Int.ofNat 83916, Int.negSucc 83755, Int.ofNat 4992, Int.ofNat 43916, Int.negSucc 32171, Int.negSucc 813,
    Int.ofNat 15035, Int.negSucc 10088, Int.ofNat 408, Int.ofNat 3807, Int.negSucc 2824, Int.ofNat 570, Int.ofNat 626, Int.negSucc 647,
    Int.ofNat 259, Int.ofNat 17, Int.negSucc 90, Int.ofNat 60, Int.negSucc 19, Int.negSucc 0, Int.ofNat 5, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6041817258, Int.ofNat 10680421789, Int.negSucc 6008978855, Int.negSucc 1591570771, Int.ofNat 8840593545, Int.negSucc 11249351688, Int.ofNat 7406317826, Int.negSucc 511102098,
    Int.negSucc 4722009625, Int.ofNat 6049131971, Int.negSucc 4514005880, Int.ofNat 2340873055, Int.negSucc 872961253, Int.ofNat 233502995, Int.negSucc 44215166, Int.ofNat 5351508,
    Int.negSucc 58841, Int.negSucc 34684, Int.negSucc 9182, Int.negSucc 102120, Int.ofNat 49176, Int.ofNat 11205, Int.ofNat 31722, Int.ofNat 61819,
    Int.negSucc 81259, Int.ofNat 94701, Int.negSucc 116446, Int.ofNat 35147, Int.negSucc 11140, Int.negSucc 115566, Int.ofNat 148580, Int.negSucc 102384,
    Int.ofNat 93694, Int.ofNat 101928, Int.negSucc 153780, Int.ofNat 108511, Int.negSucc 72752, Int.negSucc 80566, Int.ofNat 141246, Int.negSucc 98044,
    Int.negSucc 13912, Int.ofNat 114473, Int.negSucc 75821, Int.negSucc 16975, Int.ofNat 56405, Int.negSucc 30904, Int.negSucc 7416, Int.ofNat 19192,
    Int.negSucc 10293, Int.negSucc 1168, Int.ofNat 5017, Int.negSucc 3092, Int.ofNat 310, Int.ofNat 920, Int.negSucc 775, Int.ofNat 252,
    Int.ofNat 67, Int.negSucc 126, Int.ofNat 73, Int.negSucc 18, Int.negSucc 5, Int.ofNat 8, Int.negSucc 5, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 42265163527, Int.ofNat 82503857803, Int.negSucc 70907702763, Int.ofNat 41915382263, Int.negSucc 78375626, Int.negSucc 36464740309, Int.ofNat 50788612015, Int.negSucc 41338455046,
    Int.ofNat 20899383122, Int.negSucc 3914663838, Int.negSucc 3624374970, Int.ofNat 4091137843, Int.negSucc 2228008259, Int.ofNat 781096070, Int.negSucc 185505194, Int.ofNat 30282347,
    Int.negSucc 2482824, Int.negSucc 339505, Int.negSucc 101607, Int.negSucc 41331, Int.ofNat 222330, Int.negSucc 76138, Int.ofNat 121286, Int.negSucc 140219,
    Int.ofNat 9050, Int.ofNat 8851, Int.negSucc 118386, Int.ofNat 144761, Int.negSucc 168576, Int.ofNat 117691, Int.ofNat 31553, Int.negSucc 65642,
    Int.ofNat 194107, Int.negSucc 156998, Int.ofNat 7155, Int.ofNat 50551, Int.negSucc 138097, Int.ofNat 111259, Int.negSucc 14263, Int.negSucc 66488,
    Int.ofNat 98224, Int.negSucc 34269, Int.negSucc 33263, Int.ofNat 45472, Int.negSucc 18776, Int.negSucc 7900, Int.ofNat 14406, Int.negSucc 8421,
    Int.ofNat 305, Int.ofNat 3454, Int.negSucc 3014, Int.ofNat 1020, Int.ofNat 443, Int.negSucc 776, Int.ofNat 456, Int.negSucc 75,
    Int.negSucc 102, Int.ofNat 107, Int.negSucc 52, Int.ofNat 8, Int.ofNat 8, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 31114824083, Int.negSucc 56963563454, Int.ofNat 36470961351, Int.ofNat 2657607340, Int.negSucc 47097558584, Int.ofNat 71876622136, Int.negSucc 63083349706, Int.ofNat 31025233043,
    Int.ofNat 837173578, Int.negSucc 16635970752, Int.ofNat 16641670915, Int.negSucc 9987179968, Int.ofNat 4139980789, Int.negSucc 1215523223, Int.ofNat 251849726, Int.negSucc 34794755,
    Int.ofNat 1664136, Int.ofNat 193417, Int.ofNat 101237, Int.ofNat 224748, Int.negSucc 62203, Int.negSucc 73116, Int.negSucc 11642, Int.negSucc 132543,
    Int.ofNat 139651, Int.negSucc 147042, Int.ofNat 107804, Int.negSucc 44492, Int.negSucc 22743, Int.ofNat 156794, Int.negSucc 113636, Int.ofNat 125086,
    Int.negSucc 50307, Int.negSucc 103774, Int.ofNat 96530, Int.negSucc 84573, Int.ofNat 21666, Int.ofNat 49441, Int.negSucc 57326, Int.ofNat 31936,
    Int.ofNat 12492, Int.negSucc 17180, Int.ofNat 2910, Int.negSucc 4168, Int.ofNat 9981, Int.negSucc 4175, Int.negSucc 7975, Int.ofNat 10137,
    Int.negSucc 2762, Int.negSucc 4031, Int.ofNat 4677, Int.negSucc 1540, Int.negSucc 1031, Int.ofNat 1479, Int.negSucc 706, Int.negSucc 41,
    Int.ofNat 298, Int.negSucc 217, Int.ofNat 68, Int.ofNat 15, Int.negSucc 32, Int.ofNat 21, Int.negSucc 7, Int.ofNat 0,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 39709582753, Int.negSucc 79991539015, Int.ofNat 76903725189, Int.negSucc 61055698295, Int.ofNat 29848410006, Int.ofNat 7319446963, Int.negSucc 34883112865, Int.ofNat 43018412250,
    Int.negSucc 34212874704, Int.ofNat 19080437675, Int.negSucc 7074330309, Int.ofNat 1233463845, Int.ofNat 311286721, Int.negSucc 284446056, Int.ofNat 94618013, Int.negSucc 19876523,
    Int.ofNat 2329123, Int.ofNat 451242, Int.ofNat 79971, Int.negSucc 66285, Int.negSucc 219934, Int.ofNat 29949, Int.negSucc 73978, Int.ofNat 97597,
    Int.negSucc 30115, Int.negSucc 8462, Int.ofNat 52159, Int.negSucc 50316, Int.ofNat 118991, Int.negSucc 32909, Int.negSucc 656, Int.ofNat 8006,
    Int.negSucc 90490, Int.ofNat 30695, Int.ofNat 15287, Int.negSucc 25647, Int.ofNat 16812, Int.ofNat 19824, Int.negSucc 30213, Int.ofNat 9236,
    Int.ofNat 44284, Int.negSucc 50783, Int.negSucc 9626, Int.ofNat 53533, Int.negSucc 31378, Int.negSucc 16351, Int.ofNat 31351, Int.negSucc 12322,
    Int.negSucc 8457, Int.ofNat 12280, Int.negSucc 4697, Int.negSucc 2197, Int.ofNat 3650, Int.negSucc 1800, Int.negSucc 89, Int.ofNat 746,
    Int.negSucc 537, Int.ofNat 158, Int.ofNat 50, Int.negSucc 87, Int.ofNat 52, Int.negSucc 17, Int.ofNat 0, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 45989755058, Int.ofNat 87913029170, Int.negSucc 68648907448, Int.ofNat 25423060194, Int.ofNat 32137402818, Int.negSucc 76588011052, Int.ofNat 85689056669, Int.negSucc 61656881254,
    Int.ofNat 26377188712, Int.negSucc 892240068, Int.negSucc 8410421393, Int.ofNat 7302824918, Int.negSucc 3619614587, Int.ofNat 1197004794, Int.negSucc 272334965, Int.ofNat 42167440,
    Int.negSucc 2913372, Int.negSucc 333107, Int.negSucc 289295, Int.negSucc 76622, Int.ofNat 58162, Int.ofNat 61408, Int.ofNat 38735, Int.negSucc 27644,
    Int.ofNat 12021, Int.ofNat 5716, Int.ofNat 38440, Int.ofNat 33636, Int.negSucc 15895, Int.negSucc 2232, Int.negSucc 62561, Int.ofNat 16863,
    Int.negSucc 24684, Int.ofNat 16659, Int.ofNat 38769, Int.negSucc 82962, Int.ofNat 80438, Int.negSucc 9986, Int.negSucc 68172, Int.ofNat 118950,
    Int.negSucc 68450, Int.negSucc 59219, Int.ofNat 118104, Int.negSucc 49144, Int.negSucc 48276, Int.ofNat 66916, Int.negSucc 18854, Int.negSucc 23447,
    Int.ofNat 25874, Int.negSucc 6706, Int.negSucc 7040, Int.ofNat 7850, Int.negSucc 2697, Int.negSucc 1141, Int.ofNat 1845, Int.negSucc 945,
    Int.ofNat 67, Int.ofNat 258, Int.negSucc 213, Int.ofNat 83, Int.negSucc 3, Int.negSucc 19, Int.ofNat 15, Int.negSucc 6,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 9335341093, Int.ofNat 21219705426, Int.negSucc 29080536162, Int.ofNat 40188788318, Int.negSucc 47420759414, Int.ofNat 42916458365, Int.negSucc 26149044069, Int.ofNat 5623325468,
    Int.ofNat 8457608224, Int.negSucc 12274171272, Int.ofNat 9202340859, Int.negSucc 4662976010, Int.ofNat 1671764249, Int.negSucc 424336975, Int.ofNat 75154271, Int.negSucc 7931128,
    Int.negSucc 146526, Int.negSucc 210527, Int.ofNat 22360, Int.ofNat 192181, Int.negSucc 52996, Int.ofNat 138142, Int.negSucc 149554, Int.ofNat 107188,
    Int.negSucc 21016, Int.ofNat 6653, Int.ofNat 91452, Int.negSucc 148244, Int.ofNat 109175, Int.negSucc 127486, Int.ofNat 37296, Int.ofNat 52402,
    Int.negSucc 111818, Int.ofNat 149115, Int.negSucc 127961, Int.ofNat 33817, Int.ofNat 106131, Int.negSucc 173528, Int.ofNat 140696, Int.negSucc 8627,
    Int.negSucc 146243, Int.ofNat 169760, Int.negSucc 33722, Int.negSucc 105217, Int.ofNat 108324, Int.negSucc 15729, Int.negSucc 51692, Int.ofNat 45894,
    Int.negSucc 6692, Int.negSucc 17037, Int.ofNat 15165, Int.negSucc 3581, Int.negSucc 3616, Int.ofNat 4044, Int.negSucc 1622, Int.negSucc 249,
    Int.ofNat 746, Int.negSucc 482, Int.ofNat 132, Int.ofNat 42, Int.negSucc 70, Int.ofNat 42, Int.negSucc 14, Int.ofNat 1,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p6 : List (List Int) := [
  [
    Int.ofNat 31726612793, Int.negSucc 62926555393, Int.ofNat 57187414572, Int.negSucc 39238077907, Int.ofNat 9434129124, Int.ofNat 21320289057, Int.negSucc 39398825893, Int.ofNat 39296936890,
    Int.negSucc 26748767822, Int.ofNat 12292859838, Int.negSucc 2949532684, Int.negSucc 537651884, Int.ofNat 841104289, Int.negSucc 389486386, Int.ofNat 106825243, Int.negSucc 19804741,
    Int.ofNat 2076177, Int.ofNat 72881, Int.ofNat 409473, Int.negSucc 253980, Int.ofNat 112722, Int.negSucc 98664, Int.negSucc 9859, Int.ofNat 175901,
    Int.negSucc 214142, Int.ofNat 241297, Int.negSucc 253402, Int.ofNat 113369, Int.negSucc 7796, Int.negSucc 121958, Int.ofNat 226248, Int.negSucc 235854,
    Int.ofNat 156686, Int.negSucc 22762, Int.negSucc 120808, Int.ofNat 235067, Int.negSucc 209289, Int.ofNat 61997, Int.ofNat 115186, Int.negSucc 224232,
    Int.ofNat 165474, Int.ofNat 29606, Int.negSucc 172673, Int.ofNat 131345, Int.ofNat 10574, Int.negSucc 90758, Int.ofNat 62666, Int.ofNat 1916,
    Int.negSucc 32468, Int.ofNat 22680, Int.negSucc 2177, Int.negSucc 7894, Int.ofNat 6660, Int.negSucc 1917, Int.negSucc 998, Int.ofNat 1418,
    Int.negSucc 738, Int.ofNat 110, Int.ofNat 138, Int.negSucc 136, Int.ofNat 67, Int.negSucc 16, Int.negSucc 3, Int.ofNat 6,
    Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 5897787304, Int.ofNat 10757099462, Int.negSucc 5496180084, Int.negSucc 6873712425, Int.ofNat 23933222847, Int.negSucc 37459162867, Int.ofNat 39902146971, Int.negSucc 30903119188,
    Int.ofNat 17017849069, Int.negSucc 5674720579, Int.ofNat 9085048, Int.ofNat 1275980089, Int.negSucc 835794869, Int.ofNat 308600585, Int.negSucc 74924746, Int.ofNat 12448319,
    Int.negSucc 1008758, Int.ofNat 70585, Int.negSucc 106085, Int.negSucc 153091, Int.ofNat 275750, Int.negSucc 308820, Int.ofNat 381452, Int.negSucc 349919,
    Int.ofNat 202365, Int.negSucc 84026, Int.negSucc 112436, Int.ofNat 260225, Int.negSucc 321947, Int.ofNat 298287, Int.negSucc 176382, Int.negSucc 12000,
    Int.ofNat 193710, Int.negSucc 276141, Int.ofNat 260156, Int.negSucc 114683, Int.negSucc 98386, Int.ofNat 241583, Int.negSucc 238221, Int.ofNat 84806,
    Int.ofNat 125235, Int.negSucc 221471, Int.ofNat 118603, Int.ofNat 60023, Int.negSucc 133121, Int.ofNat 69505, Int.ofNat 23000, Int.negSucc 54330,
    Int.ofNat 28748, Int.ofNat 4217, Int.negSucc 15676, Int.ofNat 9692, Int.negSucc 913, Int.negSucc 2972, Int.ofNat 2527, Int.negSucc 860,
    Int.negSucc 184, Int.ofNat 406, Int.negSucc 250, Int.ofNat 73, Int.ofNat 12, Int.negSucc 27, Int.ofNat 17, Int.negSucc 6,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 15005837597, Int.ofNat 30372245549, Int.negSucc 30594156783, Int.ofNat 28761635927, Int.negSucc 23486693368, Int.ofNat 15298556587, Int.negSucc 6635466117, Int.ofNat 269496490,
    Int.ofNat 2535005120, Int.negSucc 2529576303, Int.ofNat 1421289637, Int.negSucc 488001034, Int.ofNat 76522921, Int.ofNat 12457766, Int.negSucc 9672763, Int.ofNat 3034796,
    Int.negSucc 850965, Int.ofNat 313438, Int.negSucc 468214, Int.ofNat 495588, Int.negSucc 353983, Int.ofNat 232831, Int.negSucc 87687, Int.negSucc 147470,
    Int.ofNat 292003, Int.negSucc 392224, Int.ofNat 408884, Int.negSucc 302285, Int.ofNat 118516, Int.ofNat 92710, Int.negSucc 267220, Int.ofNat 355788,
    Int.negSucc 288727, Int.ofNat 120960, Int.ofNat 86645, Int.negSucc 258694, Int.ofNat 288995, Int.negSucc 159282, Int.negSucc 50750, Int.ofNat 216074,
    Int.negSucc 224330, Int.ofNat 63612, Int.ofNat 119665, Int.negSucc 161297, Int.ofNat 59789, Int.ofNat 51384, Int.negSucc 75371, Int.ofNat 30900,
    Int.ofNat 14049, Int.negSucc 24980, Int.ofNat 12471, Int.ofNat 1125, Int.negSucc 5802, Int.ofNat 3936, Int.negSucc 870, Int.negSucc 704,
    Int.ofNat 827, Int.negSucc 412, Int.ofNat 67, Int.ofNat 66, Int.negSucc 70, Int.ofNat 37, Int.negSucc 11, Int.ofNat 0,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8298198176, Int.negSucc 16867386473, Int.ofNat 16439618495, Int.negSucc 12769291211, Int.ofNat 4695941994, Int.ofNat 5639864547, Int.negSucc 13766651723, Int.ofNat 16248140357,
    Int.negSucc 13257293829, Int.ofNat 7903450543, Int.negSucc 3378066446, Int.ofNat 937080306, Int.negSucc 105232803, Int.negSucc 32646398, Int.ofNat 18535769, Int.negSucc 5058656,
    Int.ofNat 965430, Int.negSucc 182209, Int.ofNat 172636, Int.ofNat 24632, Int.negSucc 266093, Int.ofNat 359055, Int.negSucc 461852, Int.ofNat 475510,
    Int.negSucc 367907, Int.ofNat 202676, Int.ofNat 12984, Int.negSucc 225350, Int.ofNat 370195, Int.negSucc 387760, Int.ofNat 297461, Int.negSucc 98049,
    Int.negSucc 130780, Int.ofNat 283697, Int.negSucc 316689, Int.ofNat 206753, Int.ofNat 1531, Int.negSucc 192793, Int.ofNat 258328, Int.negSucc 166118,
    Int.negSucc 25220, Int.ofNat 174397, Int.negSucc 164508, Int.ofNat 29825, Int.ofNat 84959, Int.negSucc 90739, Int.ofNat 25264, Int.ofNat 28003,
    Int.negSucc 33975, Int.ofNat 12938, Int.ofNat 4943, Int.negSucc 9016, Int.ofNat 4870, Int.negSucc 343, Int.negSucc 1460, Int.ofNat 1230,
    Int.negSucc 471, Int.negSucc 15, Int.ofNat 149, Int.negSucc 111, Int.ofNat 46, Int.negSucc 7, Int.negSucc 4, Int.ofNat 5,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 5039591296, Int.negSucc 9695782232, Int.ofNat 8757910970, Int.negSucc 8043907135, Int.ofNat 8628554723, Int.negSucc 10704284358, Int.ofNat 12832046107, Int.negSucc 13011918172,
    Int.ofNat 10587560997, Int.negSucc 6769260227, Int.ofNat 3345688401, Int.negSucc 1251312216, Int.ofNat 343953546, Int.negSucc 66717361, Int.ofNat 8230943, Int.negSucc 420028,
    Int.ofNat 276000, Int.negSucc 448694, Int.ofNat 461130, Int.negSucc 522554, Int.ofNat 477347, Int.negSucc 345866, Int.ofNat 189172, Int.ofNat 21870,
    Int.negSucc 222422, Int.ofNat 372675, Int.negSucc 429874, Int.ofNat 388187, Int.negSucc 229437, Int.ofNat 14983, Int.ofNat 190819, Int.negSucc 331922,
    Int.ofNat 336497, Int.negSucc 210924, Int.ofNat 11354, Int.ofNat 180277, Int.negSucc 273994, Int.ofNat 218656, Int.negSucc 51460, Int.negSucc 126221,
    Int.ofNat 204755, Int.negSucc 134308, Int.negSucc 18123, Int.ofNat 117999, Int.negSucc 97834, Int.ofNat 12297, Int.ofNat 45874, Int.negSucc 43586,
    Int.ofNat 11681, Int.ofNat 11042, Int.negSucc 13476, Int.ofNat 5714, Int.ofNat 882, Int.negSucc 2761, Int.ofNat 1779, Int.negSucc 428,
    Int.negSucc 240, Int.ofNat 312, Int.negSucc 167, Int.ofNat 41, Int.ofNat 12, Int.negSucc 19, Int.ofNat 11, Int.negSucc 4,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 7638132699, Int.ofNat 15165673349, Int.negSucc 14505512985, Int.ofNat 12795430288, Int.negSucc 10142808684, Int.ofNat 7298750775, Int.negSucc 4982130398, Int.ofNat 3379374573,
    Int.negSucc 2277118496, Int.ofNat 1449124677, Int.negSucc 821761114, Int.ofNat 397295722, Int.negSucc 157405142, Int.ofNat 48666144, Int.negSucc 11297537, Int.ofNat 2257588,
    Int.negSucc 668837, Int.ofNat 330813, Int.negSucc 217945, Int.ofNat 73625, Int.ofNat 130225, Int.negSucc 277723, Int.ofNat 393207, Int.negSucc 441815,
    Int.ofNat 403664, Int.negSucc 274269, Int.ofNat 92743, Int.ofNat 110802, Int.negSucc 283400, Int.ofNat 357563, Int.negSucc 324821, Int.ofNat 183683,
    Int.ofNat 17942, Int.negSucc 196074, Int.ofNat 280294, Int.negSucc 239543, Int.ofNat 92228, Int.ofNat 86812, Int.negSucc 199734, Int.ofNat 188396,
    Int.negSucc 67114, Int.negSucc 77525, Int.ofNat 140121, Int.negSucc 87849, Int.negSucc 10721, Int.ofNat 64902, Int.negSucc 50119, Int.ofNat 7181,
    Int.ofNat 19070, Int.negSucc 18517, Int.ofNat 6233, Int.ofNat 2754, Int.negSucc 4560, Int.ofNat 2510, Int.negSucc 336, Int.negSucc 583,
    Int.ofNat 561, Int.negSucc 257, Int.ofNat 35, Int.ofNat 44, Int.negSucc 43, Int.ofNat 23, Int.negSucc 7, Int.ofNat 0,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1192608782, Int.negSucc 2799591793, Int.ofNat 3896999217, Int.negSucc 4974691800, Int.ofNat 4753566987, Int.negSucc 2424850575, Int.negSucc 1228154585, Int.ofNat 4238087371,
    Int.negSucc 5150402925, Int.ofNat 4120696085, Int.negSucc 2384643872, Int.ofNat 1014530868, Int.negSucc 313195967, Int.ofNat 68177712, Int.negSucc 9864488, Int.ofNat 665835,
    Int.negSucc 98666, Int.ofNat 334428, Int.negSucc 371081, Int.ofNat 417875, Int.negSucc 432667, Int.ofNat 356060, Int.negSucc 233081, Int.ofNat 77963,
    Int.ofNat 99820, Int.negSucc 254612, Int.ofNat 340594, Int.negSucc 352413, Int.ofNat 264363, Int.negSucc 104346, Int.negSucc 75584, Int.ofNat 224990,
    Int.negSucc 285900, Int.ofNat 233690, Int.negSucc 93820, Int.negSucc 70805, Int.ofNat 189401, Int.negSucc 205478, Int.ofNat 115300, Int.ofNat 23833,
    Int.negSucc 128673, Int.ofNat 137422, Int.negSucc 55345, Int.negSucc 43008, Int.ofNat 80720, Int.negSucc 48305, Int.negSucc 3977, Int.ofNat 29298,
    Int.negSucc 22271, Int.ofNat 4457, Int.ofNat 6103, Int.negSucc 6634, Int.ofNat 2855, Int.ofNat 188, Int.negSucc 1139, Int.ofNat 831,
    Int.negSucc 292, Int.negSucc 21, Int.ofNat 100, Int.negSucc 73, Int.ofNat 31, Int.negSucc 6, Int.negSucc 2, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4058463832, Int.negSucc 7670656625, Int.ofNat 6273549342, Int.negSucc 4271284847, Int.ofNat 2874733823, Int.negSucc 3224209427, Int.ofNat 4997540173, Int.negSucc 6528101013,
    Int.ofNat 6432825332, Int.negSucc 4793296819, Int.ofNat 2720678160, Int.negSucc 1173312017, Int.ofNat 380015488, Int.negSucc 90869577, Int.ofNat 15691616, Int.negSucc 1971157,
    Int.ofNat 440329, Int.negSucc 340785, Int.ofNat 223170, Int.negSucc 115194, Int.negSucc 14871, Int.ofNat 151977, Int.negSucc 262454, Int.ofNat 322117,
    Int.negSucc 333012, Int.ofNat 265862, Int.negSucc 145106, Int.negSucc 5363, Int.ofNat 155439, Int.negSucc 251748, Int.ofNat 270206, Int.negSucc 201286,
    Int.ofNat 67766, Int.ofNat 82307, Int.negSucc 185668, Int.ofNat 203116, Int.negSucc 132284, Int.ofNat 7714, Int.ofNat 104483, Int.negSucc 146267,
    Int.ofNat 101384, Int.negSucc 5485, Int.negSucc 73490, Int.ofNat 84253, Int.negSucc 35194, Int.negSucc 19869, Int.ofNat 38632, Int.negSucc 22840,
    Int.negSucc 125, Int.ofNat 10714, Int.negSucc 8548, Int.ofNat 2412, Int.ofNat 1385, Int.negSucc 1959, Int.ofNat 1050, Int.negSucc 174,
    Int.negSucc 192, Int.ofNat 201, Int.negSucc 101, Int.ofNat 24, Int.ofNat 7, Int.negSucc 11, Int.ofNat 7, Int.negSucc 2,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p7 : List (List Int) := [
  [
    Int.negSucc 2204542654, Int.ofNat 4474818748, Int.negSucc 4659516780, Int.ofNat 4860281571, Int.negSucc 4820209767, Int.ofNat 4262695345, Int.negSucc 3158501863, Int.ofNat 1827500418,
    Int.negSucc 721254359, Int.ofNat 96205549, Int.ofNat 102373079, Int.negSucc 89521257, Int.ofNat 38273963, Int.negSucc 10139737, Int.ofNat 1713220, Int.negSucc 132743,
    Int.ofNat 37959, Int.negSucc 173141, Int.ofNat 240992, Int.negSucc 285841, Int.ofNat 311330, Int.negSucc 288564, Int.ofNat 216756, Int.negSucc 118740,
    Int.negSucc 4732, Int.ofNat 127569, Int.negSucc 214950, Int.ofNat 255264, Int.negSucc 227652, Int.ofNat 139213, Int.negSucc 15373, Int.negSucc 105841,
    Int.ofNat 184829, Int.negSucc 191344, Int.ofNat 123974, Int.negSucc 15831, Int.negSucc 87372, Int.ofNat 139347, Int.negSucc 117728, Int.ofNat 40625,
    Int.ofNat 44660, Int.negSucc 88626, Int.ofNat 69854, Int.negSucc 12120, Int.negSucc 35201, Int.ofNat 41873, Int.negSucc 18169, Int.negSucc 6382,
    Int.ofNat 14441, Int.negSucc 9050, Int.ofNat 1155, Int.ofNat 2728, Int.negSucc 2614, Int.ofNat 1084, Int.ofNat 41, Int.negSucc 388,
    Int.ofNat 293, Int.negSucc 114, Int.ofNat 6, Int.ofNat 26, Int.negSucc 22, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 454027692, Int.ofNat 741999628, Int.negSucc 233113873, Int.negSucc 455845808, Int.ofNat 822620150, Int.negSucc 402130493, Int.negSucc 671621396, Int.ofNat 1692903791,
    Int.negSucc 2034042980, Int.ofNat 1657939013, Int.negSucc 988548717, Int.ofNat 438765159, Int.negSucc 144223197, Int.ofNat 34638533, Int.negSucc 6028709, Int.ofNat 832018,
    Int.negSucc 274135, Int.ofNat 251977, Int.negSucc 190851, Int.ofNat 123355, Int.negSucc 41880, Int.negSucc 51775, Int.ofNat 138483, Int.negSucc 196594,
    Int.ofNat 227146, Int.negSucc 208067, Int.ofNat 146870, Int.negSucc 55465, Int.negSucc 49285, Int.ofNat 134659, Int.negSucc 178590, Int.ofNat 165022,
    Int.negSucc 100136, Int.ofNat 4421, Int.ofNat 82943, Int.negSucc 128214, Int.ofNat 116718, Int.negSucc 55629, Int.negSucc 21956, Int.ofNat 75926,
    Int.negSucc 81149, Int.ofNat 41324, Int.ofNat 13066, Int.negSucc 44513, Int.ofNat 37744, Int.negSucc 9460, Int.negSucc 12744, Int.ofNat 16326,
    Int.negSucc 7843, Int.negSucc 798, Int.ofNat 3949, Int.negSucc 2873, Int.ofNat 832, Int.ofNat 346, Int.negSucc 550, Int.ofNat 323,
    Int.negSucc 88, Int.negSucc 24, Int.ofNat 42, Int.negSucc 26, Int.ofNat 10, Int.negSucc 1, Int.negSucc 1, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 523346550, Int.negSucc 1035665387, Int.ofNat 1011084809, Int.negSucc 1001138611, Int.ofNat 1034871216, Int.negSucc 1091899612, Int.ofNat 1088559205, Int.negSucc 948404678,
    Int.ofNat 685438962, Int.negSucc 397461959, Int.ofNat 180013756, Int.negSucc 61985999, Int.ofNat 15803444, Int.negSucc 2937015, Int.ofNat 405610, Int.negSucc 57247,
    Int.negSucc 3089, Int.ofNat 69090, Int.negSucc 126721, Int.ofNat 169911, Int.negSucc 196066, Int.ofNat 199483, Int.negSucc 170528, Int.ofNat 118774,
    Int.negSucc 46114, Int.negSucc 34796, Int.ofNat 104803, Int.negSucc 151362, Int.ofNat 159329, Int.negSucc 126655, Int.ofNat 60957, Int.ofNat 17801,
    Int.negSucc 85162, Int.ofNat 118251, Int.negSucc 105267, Int.ofNat 54941, Int.ofNat 10759, Int.negSucc 62866, Int.ofNat 78486, Int.negSucc 54504,
    Int.ofNat 8366, Int.ofNat 32008, Int.negSucc 44473, Int.ofNat 27335, Int.ofNat 413, Int.negSucc 17016, Int.ofNat 15845, Int.negSucc 5562,
    Int.negSucc 2692, Int.ofNat 4749, Int.negSucc 2842, Int.ofNat 492, Int.ofNat 635, Int.negSucc 680, Int.ofNat 335, Int.negSucc 55,
    Int.negSucc 55, Int.ofNat 59, Int.negSucc 31, Int.ofNat 9, Int.ofNat 0, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 255364161, Int.ofNat 504210765, Int.negSucc 485080923, Int.ofNat 454160098, Int.negSucc 410732256, Int.ofNat 351478889, Int.negSucc 274805033, Int.ofNat 188215507,
    Int.negSucc 108287778, Int.ofNat 50293708, Int.negSucc 18106204, Int.ofNat 4816048, Int.negSucc 845318, Int.ofNat 113, Int.ofNat 133038, Int.negSucc 155489,
    Int.ofNat 164840, Int.negSucc 164432, Int.ofNat 142966, Int.negSucc 111732, Int.ofNat 63023, Int.negSucc 9145, Int.negSucc 49186, Int.ofNat 97048,
    Int.negSucc 129925, Int.ofNat 138163, Int.negSucc 117641, Int.ofNat 74985, Int.negSucc 14109, Int.negSucc 44744, Int.ofNat 89818, Int.negSucc 105104,
    Int.ofNat 87791, Int.negSucc 43677, Int.negSucc 10864, Int.ofNat 53986, Int.negSucc 71110, Int.ofNat 56238, Int.negSucc 19889, Int.negSucc 18482,
    Int.ofNat 39760, Int.negSucc 35898, Int.ofNat 13908, Int.ofNat 8979, Int.negSucc 18468, Int.ofNat 13290, Int.negSucc 2661, Int.negSucc 4257,
    Int.ofNat 5037, Int.negSucc 2517, Int.ofNat 92, Int.ofNat 883, Int.negSucc 762, Int.ofNat 323, Int.negSucc 16, Int.negSucc 86,
    Int.ofNat 73, Int.negSucc 34, Int.ofNat 7, Int.ofNat 2, Int.negSucc 3, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 59756889, Int.negSucc 116711807, Int.ofNat 108512959, Int.negSucc 95527275, Int.ofNat 78720873, Int.negSucc 59534921, Int.ofNat 40137780, Int.negSucc 23255208,
    Int.ofNat 11089853, Int.negSucc 4120336, Int.ofNat 1077230, Int.negSucc 110543, Int.negSucc 94398, Int.ofNat 110236, Int.negSucc 87775, Int.ofNat 60311,
    Int.negSucc 25742, Int.negSucc 10599, Int.ofNat 48788, Int.negSucc 81432, Int.ofNat 107157, Int.negSucc 119621, Int.ofNat 116435, Int.negSucc 96740,
    Int.ofNat 61664, Int.negSucc 17229, Int.negSucc 29397, Int.ofNat 67493, Int.negSucc 89458, Int.ofNat 88119, Int.negSucc 65069, Int.ofNat 25732,
    Int.ofNat 17147, Int.negSucc 50174, Int.ofNat 62593, Int.negSucc 51237, Int.ofNat 22827, Int.ofNat 10070, Int.negSucc 32429, Int.ofNat 35990,
    Int.negSucc 22124, Int.ofNat 1089, Int.ofNat 14373, Int.negSucc 17029, Int.ofNat 9349, Int.ofNat 278, Int.negSucc 5259, Int.ofNat 4798,
    Int.negSucc 1949, Int.negSucc 324, Int.ofNat 1062, Int.negSucc 786, Int.ofNat 285, Int.ofNat 26, Int.negSucc 113, Int.ofNat 84,
    Int.negSucc 35, Int.ofNat 5, Int.ofNat 4, Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 9167248, Int.ofNat 17719908, Int.negSucc 15970011, Int.ofNat 13320963, Int.negSucc 10156104, Int.ofNat 6926307, Int.negSucc 4103309, Int.ofNat 2024421,
    Int.negSucc 786825, Int.ofNat 218401, Int.negSucc 34904, Int.ofNat 6956, Int.negSucc 19381, Int.ofNat 42363, Int.negSucc 60652, Int.ofNat 81107,
    Int.negSucc 91158, Int.ofNat 100675, Int.negSucc 95484, Int.ofNat 86689, Int.negSucc 63847, Int.ofNat 36693, Int.negSucc 3312, Int.negSucc 30060,
    Int.ofNat 56334, Int.negSucc 75025, Int.ofNat 75494, Int.negSucc 64585, Int.ofNat 37152, Int.negSucc 5323, Int.negSucc 26529, Int.ofNat 48249,
    Int.negSucc 53606, Int.ofNat 43051, Int.negSucc 19231, Int.negSucc 6815, Int.ofNat 26696, Int.negSucc 32528, Int.ofNat 24278, Int.negSucc 7620,
    Int.negSucc 8230, Int.ofNat 15838, Int.negSucc 13321, Int.ofNat 4930, Int.ofNat 2705, Int.negSucc 5562, Int.ofNat 4104, Int.negSucc 1235,
    Int.negSucc 701, Int.ofNat 1154, Int.negSucc 748, Int.ofNat 223, Int.ofNat 70, Int.negSucc 134, Int.ofNat 90, Int.negSucc 35,
    Int.ofNat 3, Int.ofNat 7, Int.negSucc 6, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1081239, Int.negSucc 2070000, Int.ofNat 1822391, Int.negSucc 1457159, Int.ofNat 1054839, Int.negSucc 677204, Int.ofNat 389064, Int.negSucc 204930,
    Int.ofNat 116901, Int.negSucc 85822, Int.ofNat 79755, Int.negSucc 80822, Int.ofNat 77946, Int.negSucc 76180, Int.ofNat 64940, Int.negSucc 56432,
    Int.ofNat 36389, Int.negSucc 20985, Int.negSucc 4231, Int.ofNat 22596, Int.negSucc 44466, Int.ofNat 57619, Int.negSucc 65373, Int.ofNat 64491,
    Int.negSucc 52044, Int.ofNat 35102, Int.negSucc 8691, Int.negSucc 13717, Int.ofNat 35422, Int.negSucc 44994, Int.ofNat 44538, Int.negSucc 32432,
    Int.ofNat 12548, Int.ofNat 7524, Int.negSucc 23315, Int.ofNat 28097, Int.negSucc 22948, Int.ofNat 10029, Int.ofNat 3696, Int.negSucc 12675,
    Int.ofNat 13811, Int.negSucc 8449, Int.ofNat 930, Int.ofNat 4236, Int.negSucc 5175, Int.ofNat 3101, Int.negSucc 492, Int.negSucc 987,
    Int.ofNat 1151, Int.negSucc 655, Int.ofNat 145, Int.ofNat 111, Int.negSucc 148, Int.ofNat 91, Int.negSucc 32, Int.ofNat 0,
    Int.ofNat 9, Int.negSucc 7, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 130683, Int.ofNat 251201, Int.negSucc 223320, Int.ofNat 184182, Int.negSucc 142833, Int.ofNat 106296, Int.negSucc 79980, Int.ofNat 62265,
    Int.negSucc 51945, Int.ofNat 42350, Int.negSucc 34179, Int.ofNat 22474, Int.negSucc 11742, Int.negSucc 2739, Int.ofNat 14906, Int.negSucc 29488,
    Int.ofNat 39898, Int.negSucc 50046, Int.ofNat 54288, Int.negSucc 55061, Int.ofNat 49597, Int.negSucc 38765, Int.ofNat 24138, Int.negSucc 5563,
    Int.negSucc 11448, Int.ofNat 27515, Int.negSucc 36235, Int.ofNat 38929, Int.negSucc 32735, Int.ofNat 20404, Int.negSucc 4707, Int.negSucc 10742,
    Int.ofNat 20887, Int.negSucc 24216, Int.ofNat 19476, Int.negSucc 9642, Int.negSucc 1592, Int.ofNat 9841, Int.negSucc 12493, Int.ofNat 9606,
    Int.negSucc 3630, Int.negSucc 1989, Int.ofNat 4739, Int.negSucc 4242, Int.ofNat 1975, Int.ofNat 163, Int.negSucc 1146, Int.ofNat 1058,
    Int.negSucc 523, Int.ofNat 61, Int.ofNat 143, Int.negSucc 152, Int.ofNat 87, Int.negSucc 27, Int.negSucc 3, Int.ofNat 10,
    Int.negSucc 8, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p8 : List (List Int) := [
  [
    Int.ofNat 4331, Int.negSucc 10274, Int.ofNat 4070, Int.negSucc 1765, Int.negSucc 6151, Int.ofNat 9572, Int.negSucc 16301, Int.ofNat 19940,
    Int.negSucc 25074, Int.ofNat 29774, Int.negSucc 33152, Int.ofNat 38641, Int.negSucc 38923, Int.ofNat 43647, Int.negSucc 39302, Int.ofNat 41134,
    Int.negSucc 31445, Int.ofNat 28558, Int.negSucc 14714, Int.ofNat 6979, Int.ofNat 7183, Int.negSucc 16981, Int.ofNat 25694, Int.negSucc 32246,
    Int.ofNat 30743, Int.negSucc 29367, Int.ofNat 18037, Int.negSucc 9266, Int.negSucc 4504, Int.ofNat 13438, Int.negSucc 19553, Int.ofNat 20409,
    Int.negSucc 15110, Int.ofNat 7824, Int.ofNat 1609, Int.negSucc 7844, Int.ofNat 10858, Int.negSucc 9182, Int.ofNat 4832, Int.ofNat 162,
    Int.negSucc 3537, Int.ofNat 4336, Int.negSucc 3005, Int.ofNat 915, Int.ofNat 646, Int.negSucc 1165, Int.ofNat 893, Int.negSucc 369,
    Int.negSucc 18, Int.ofNat 165, Int.negSucc 148, Int.ofNat 77, Int.negSucc 20, Int.negSucc 6, Int.ofNat 12, Int.negSucc 8,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 19730, Int.negSucc 37672, Int.ofNat 39763, Int.negSucc 38222, Int.ofNat 40139, Int.negSucc 38421, Int.ofNat 39483, Int.negSucc 37186,
    Int.ofNat 36704, Int.negSucc 33454, Int.ofNat 30673, Int.negSucc 26126, Int.ofNat 20492, Int.negSucc 14646, Int.ofNat 6351, Int.ofNat 100,
    Int.negSucc 9620, Int.ofNat 15122, Int.negSucc 23095, Int.ofNat 25527, Int.negSucc 28660, Int.ofNat 26358, Int.negSucc 22704, Int.ofNat 15958,
    Int.negSucc 6989, Int.negSucc 1043, Int.ofNat 10083, Int.negSucc 14531, Int.ofNat 17660, Int.negSucc 15493, Int.ofNat 11128, Int.negSucc 4559,
    Int.negSucc 2256, Int.ofNat 6909, Int.negSucc 9261, Int.ofNat 8016, Int.negSucc 4879, Int.ofNat 763, Int.ofNat 2406, Int.negSucc 3813,
    Int.ofNat 3328, Int.negSucc 1732, Int.ofNat 65, Int.ofNat 916, Int.negSucc 1061, Int.ofNat 684, Int.negSucc 216, Int.negSucc 83,
    Int.ofNat 173, Int.negSucc 135, Int.ofNat 64, Int.negSucc 13, Int.negSucc 9, Int.ofNat 12, Int.negSucc 8, Int.ofNat 3,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5678, Int.ofNat 12127, Int.negSucc 10740, Int.ofNat 10696, Int.negSucc 8819, Int.ofNat 7709, Int.negSucc 5465, Int.ofNat 3069,
    Int.negSucc 652, Int.negSucc 3095, Int.ofNat 5345, Int.negSucc 10175, Int.ofNat 11712, Int.negSucc 16824, Int.ofNat 16928, Int.negSucc 20965,
    Int.ofNat 18963, Int.negSucc 20336, Int.ofNat 16037, Int.negSucc 13715, Int.ofNat 7922, Int.negSucc 2429, Int.negSucc 2884, Int.ofNat 9016,
    Int.negSucc 11373, Int.ofNat 14636, Int.negSucc 12634, Int.ofNat 11056, Int.negSucc 5929, Int.ofNat 1205, Int.ofNat 3373, Int.negSucc 6846,
    Int.ofNat 7548, Int.negSucc 6911, Int.ofNat 4020, Int.negSucc 1044, Int.negSucc 1755, Int.ofNat 3151, Int.negSucc 3171, Int.ofNat 2088,
    Int.negSucc 644, Int.negSucc 494, Int.ofNat 978, Int.negSucc 867, Int.ofNat 464, Int.negSucc 81, Int.negSucc 128, Int.ofNat 167,
    Int.negSucc 116, Int.ofNat 49, Int.negSucc 5, Int.negSucc 11, Int.ofNat 12, Int.negSucc 8, Int.ofNat 3, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 8395, Int.ofNat 15076, Int.negSucc 17056, Int.ofNat 15731, Int.negSucc 17747, Int.ofNat 16848, Int.negSucc 18537, Int.ofNat 18013,
    Int.negSucc 18876, Int.ofNat 18589, Int.negSucc 18042, Int.ofNat 17767, Int.negSucc 15299, Int.ofNat 14765, Int.negSucc 10215, Int.ofNat 9209,
    Int.negSucc 3105, Int.ofNat 1628, Int.ofNat 4620, Int.negSucc 6201, Int.ofNat 10550, Int.negSucc 11519, Int.ofNat 12174, Int.negSucc 11803,
    Int.ofNat 8483, Int.negSucc 6663, Int.ofNat 1323, Int.ofNat 963, Int.negSucc 4996, Int.ofNat 6081, Int.negSucc 6494, Int.ofNat 5474,
    Int.negSucc 2962, Int.ofNat 906, Int.ofNat 1561, Int.negSucc 2526, Int.ofNat 2846, Int.negSucc 2054, Int.ofNat 949, Int.ofNat 126,
    Int.negSucc 757, Int.ofNat 877, Int.negSucc 629, Int.ofNat 262, Int.ofNat 22, Int.negSucc 150, Int.ofNat 150, Int.negSucc 93,
    Int.ofNat 34, Int.ofNat 1, Int.negSucc 13, Int.ofNat 12, Int.negSucc 7, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6510, Int.negSucc 12560, Int.ofNat 12843, Int.negSucc 12152, Int.ofNat 12237, Int.negSucc 11209, Int.ofNat 11014, Int.negSucc 9515,
    Int.ofNat 8920, Int.negSucc 6858, Int.ofNat 5767, Int.negSucc 3180, Int.ofNat 1608, Int.ofNat 1227, Int.negSucc 3057, Int.ofNat 5578,
    Int.negSucc 7191, Int.ofNat 8638, Int.negSucc 9402, Int.ofNat 9132, Int.negSucc 8551, Int.ofNat 6495, Int.negSucc 4619, Int.ofNat 1608,
    Int.ofNat 730, Int.negSucc 3178, Int.ofNat 4674, Int.negSucc 5244, Int.ofNat 5009, Int.negSucc 3638, Int.ofNat 2055, Int.negSucc 108,
    Int.negSucc 1345, Int.ofNat 2235, Int.negSucc 2378, Int.ofNat 1840, Int.negSucc 987, Int.ofNat 83, Int.ofNat 538, Int.negSucc 781,
    Int.ofNat 678, Int.negSucc 393, Int.ofNat 99, Int.ofNat 89, Int.negSucc 151, Int.ofNat 125, Int.negSucc 68, Int.ofNat 20,
    Int.ofNat 6, Int.negSucc 13, Int.ofNat 11, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1190, Int.negSucc 1567, Int.ofNat 2572, Int.negSucc 2057, Int.ofNat 3126, Int.negSucc 3001, Int.ofNat 3972, Int.negSucc 4301,
    Int.ofNat 4963, Int.negSucc 5758, Int.ofNat 5859, Int.negSucc 7028, Int.ofNat 6326, Int.negSucc 7635, Int.ofNat 5992, Int.negSucc 7070,
    Int.ofNat 4597, Int.negSucc 5024, Int.ofNat 2189, Int.negSucc 1706, Int.negSucc 695, Int.ofNat 1951, Int.negSucc 3083, Int.ofNat 4491,
    Int.negSucc 3945, Int.ofNat 4683, Int.negSucc 2868, Int.ofNat 2519, Int.negSucc 551, Int.negSucc 447, Int.ofNat 1452, Int.negSucc 2129,
    Int.ofNat 1855, Int.negSucc 1684, Int.ofNat 776, Int.negSucc 208, Int.negSucc 418, Int.ofNat 643, Int.negSucc 648, Int.ofNat 445,
    Int.negSucc 192, Int.negSucc 14, Int.ofNat 121, Int.negSucc 135, Int.ofNat 96, Int.negSucc 46, Int.ofNat 8, Int.ofNat 9,
    Int.negSucc 13, Int.ofNat 9, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3790, Int.ofNat 6806, Int.negSucc 7594, Int.ofNat 6870, Int.negSucc 7589, Int.ofNat 6919, Int.negSucc 7437, Int.ofNat 6805,
    Int.negSucc 6949, Int.ofNat 6332, Int.negSucc 5914, Int.ofNat 5304, Int.negSucc 4195, Int.ofNat 3614, Int.negSucc 1846, Int.ofNat 1362,
    Int.ofNat 784, Int.negSucc 1069, Int.ofNat 3043, Int.negSucc 3038, Int.ofNat 4177, Int.negSucc 3859, Int.ofNat 3723, Int.negSucc 3187,
    Int.ofNat 1907, Int.negSucc 1359, Int.negSucc 295, Int.ofNat 622, Int.negSucc 1679, Int.ofNat 1640, Int.negSucc 1637, Int.ofNat 1285,
    Int.negSucc 604, Int.ofNat 212, Int.ofNat 369, Int.negSucc 498, Int.ofNat 590, Int.negSucc 427, Int.ofNat 239, Int.negSucc 44,
    Int.negSucc 78, Int.ofNat 124, Int.negSucc 109, Int.ofNat 68, Int.negSucc 26, Int.negSucc 0, Int.ofNat 11, Int.negSucc 12,
    Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1482, Int.negSucc 2946, Int.ofNat 2895, Int.negSucc 2770, Int.ofNat 2671, Int.negSucc 2393, Int.ofNat 2257, Int.negSucc 1780,
    Int.ofNat 1614, Int.negSucc 913, Int.ofNat 731, Int.ofNat 165, Int.negSucc 329, Int.ofNat 1310, Int.negSucc 1403, Int.ofNat 2262,
    Int.negSucc 2215, Int.ofNat 2697, Int.negSucc 2464, Int.ofNat 2373, Int.negSucc 1969, Int.ofNat 1319, Int.negSucc 853, Int.negSucc 63,
    Int.ofNat 412, Int.negSucc 1127, Int.ofNat 1202, Int.negSucc 1367, Int.ofNat 1148, Int.negSucc 803, Int.ofNat 451, Int.ofNat 18,
    Int.negSucc 259, Int.ofNat 478, Int.negSucc 472, Int.ofNat 395, Int.negSucc 234, Int.ofNat 77, Int.ofNat 42, Int.negSucc 102,
    Int.ofNat 107, Int.negSucc 80, Int.ofNat 42, Int.negSucc 11, Int.negSucc 6, Int.ofNat 11, Int.negSucc 10, Int.ofNat 6,
    Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p9 : List (List Int) := [
  [
    Int.ofNat 928, Int.negSucc 1422, Int.ofNat 1896, Int.negSucc 1547, Int.ofNat 2002, Int.negSucc 1779, Int.ofNat 2137, Int.negSucc 2071,
    Int.ofNat 2238, Int.negSucc 2346, Int.ofNat 2223, Int.negSucc 2500, Int.ofNat 2008, Int.negSucc 2408, Int.ofNat 1542, Int.negSucc 1972,
    Int.ofNat 845, Int.negSucc 1174, Int.ofNat 43, Int.negSucc 146, Int.negSucc 654, Int.ofNat 824, Int.negSucc 1029, Int.ofNat 1380,
    Int.negSucc 971, Int.ofNat 1294, Int.negSucc 561, Int.ofNat 664, Int.negSucc 45, Int.negSucc 81, Int.ofNat 306, Int.negSucc 481,
    Int.ofNat 354, Int.negSucc 403, Int.ofNat 171, Int.negSucc 112, Int.negSucc 32, Int.ofNat 74, Int.negSucc 99, Int.ofNat 81,
    Int.negSucc 52, Int.ofNat 22, Int.negSucc 1, Int.negSucc 9, Int.ofNat 10, Int.negSucc 8, Int.ofNat 4, Int.negSucc 2,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1288, Int.ofNat 2241, Int.negSucc 2572, Int.ofNat 2247, Int.negSucc 2541, Int.ofNat 2235, Int.negSucc 2444, Int.ofNat 2160,
    Int.negSucc 2222, Int.ofNat 1967, Int.negSucc 1820, Int.ofNat 1606, Int.negSucc 1210, Int.ofNat 1063, Int.negSucc 436, Int.ofNat 384,
    Int.ofNat 367, Int.negSucc 309, Int.ofNat 993, Int.negSucc 842, Int.ofNat 1238, Int.negSucc 1054, Int.ofNat 1024, Int.negSucc 886,
    Int.ofNat 486, Int.negSucc 443, Int.negSucc 77, Int.ofNat 38, Int.negSucc 384, Int.ofNat 320, Int.negSucc 358, Int.ofNat 309,
    Int.negSucc 150, Int.ofNat 119, Int.ofNat 33, Int.negSucc 41, Int.ofNat 91, Int.negSucc 71, Int.ofNat 55, Int.negSucc 28,
    Int.ofNat 7, Int.ofNat 5, Int.negSucc 9, Int.ofNat 9, Int.negSucc 6, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 470, Int.negSucc 906, Int.ofNat 923, Int.negSucc 861, Int.ofNat 868, Int.negSucc 765, Int.ofNat 762, Int.negSucc 605,
    Int.ofNat 593, Int.negSucc 376, Int.ofNat 353, Int.negSucc 85, Int.ofNat 56, Int.ofNat 228, Int.negSucc 255, Int.ofNat 498,
    Int.negSucc 509, Int.ofNat 643, Int.negSucc 625, Int.ofNat 600, Int.negSucc 548, Int.ofNat 376, Int.negSucc 303, Int.ofNat 67,
    Int.ofNat 1, Int.negSucc 181, Int.ofNat 217, Int.negSucc 263, Int.ofNat 253, Int.negSucc 184, Int.ofNat 140, Int.negSucc 43,
    Int.negSucc 0, Int.ofNat 51, Int.negSucc 66, Int.ofNat 64, Int.negSucc 51, Int.ofNat 30, Int.negSucc 12, Int.negSucc 1,
    Int.ofNat 7, Int.negSucc 8, Int.ofNat 7, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 221, Int.negSucc 298, Int.ofNat 449, Int.negSucc 330, Int.ofNat 468, Int.negSucc 389, Int.ofNat 490, Int.negSucc 466,
    Int.ofNat 501, Int.negSucc 543, Int.ofNat 483, Int.negSucc 595, Int.ofNat 422, Int.negSucc 593, Int.ofNat 311, Int.negSucc 509,
    Int.ofNat 162, Int.negSucc 336, Int.ofNat 5, Int.negSucc 97, Int.negSucc 117, Int.ofNat 141, Int.negSucc 173, Int.ofNat 296,
    Int.negSucc 159, Int.ofNat 308, Int.negSucc 99, Int.ofNat 189, Int.negSucc 31, Int.ofNat 27, Int.ofNat 17, Int.negSucc 73,
    Int.ofNat 38, Int.negSucc 81, Int.ofNat 31, Int.negSucc 38, Int.ofNat 9, Int.negSucc 3, Int.negSucc 6, Int.ofNat 7,
    Int.negSucc 7, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 377, Int.ofNat 608, Int.negSucc 752, Int.ofNat 615, Int.negSucc 742, Int.ofNat 623, Int.negSucc 712, Int.ofNat 618,
    Int.negSucc 645, Int.ofNat 586, Int.negSucc 527, Int.ofNat 511, Int.negSucc 352, Int.ofNat 385, Int.negSucc 134, Int.ofNat 214,
    Int.ofNat 85, Int.ofNat 24, Int.ofNat 249, Int.negSucc 144, Int.ofNat 307, Int.negSucc 247, Int.ofNat 247, Int.negSucc 258,
    Int.ofNat 116, Int.negSucc 182, Int.negSucc 7, Int.negSucc 64, Int.negSucc 65, Int.ofNat 34, Int.negSucc 57, Int.ofNat 69,
    Int.negSucc 25, Int.ofNat 48, Int.negSucc 2, Int.ofNat 12, Int.ofNat 7, Int.negSucc 4, Int.ofNat 7, Int.negSucc 5,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 225, Int.negSucc 382, Int.ofNat 447, Int.negSucc 377, Int.ofNat 432, Int.negSucc 362, Int.ofNat 401, Int.negSucc 332,
    Int.ofNat 345, Int.negSucc 280, Int.ofNat 257, Int.negSucc 204, Int.ofNat 139, Int.negSucc 106, Int.ofNat 4, Int.negSucc 0,
    Int.negSucc 118, Int.ofNat 89, Int.negSucc 196, Int.ofNat 141, Int.negSucc 201, Int.ofNat 144, Int.negSucc 137, Int.ofNat 104,
    Int.negSucc 41, Int.ofNat 45, Int.ofNat 34, Int.negSucc 5, Int.ofNat 57, Int.negSucc 31, Int.ofNat 38, Int.negSucc 30,
    Int.ofNat 9, Int.negSucc 13, Int.negSucc 6, Int.ofNat 0, Int.negSucc 7, Int.ofNat 3, Int.negSucc 3, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 51, Int.ofNat 99, Int.negSucc 100, Int.ofNat 93, Int.negSucc 93, Int.ofNat 79, Int.negSucc 80, Int.ofNat 58,
    Int.negSucc 60, Int.ofNat 29, Int.negSucc 33, Int.negSucc 4, Int.negSucc 1, Int.negSucc 39, Int.ofNat 31, Int.negSucc 66,
    Int.ofNat 56, Int.negSucc 75, Int.ofNat 65, Int.negSucc 63, Int.ofNat 55, Int.negSucc 32, Int.ofNat 29, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 22, Int.negSucc 19, Int.ofNat 24, Int.negSucc 22, Int.ofNat 14, Int.negSucc 12, Int.ofNat 2,
    Int.negSucc 1, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 35, Int.ofNat 47, Int.negSucc 71, Int.ofNat 50, Int.negSucc 71, Int.ofNat 56, Int.negSucc 70, Int.ofNat 63,
    Int.negSucc 66, Int.ofNat 69, Int.negSucc 57, Int.ofNat 72, Int.negSucc 42, Int.ofNat 68, Int.negSucc 22, Int.ofNat 56,
    Int.negSucc 1, Int.ofNat 34, Int.ofNat 15, Int.ofNat 6, Int.ofNat 22, Int.negSucc 19, Int.ofNat 19, Int.negSucc 35,
    Int.ofNat 10, Int.negSucc 34, Int.ofNat 1, Int.negSucc 20, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.ofNat 7,
    Int.negSucc 0, Int.ofNat 7, Int.negSucc 0, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LL_ccc6_M : List (List Int) := st_LL_ccc6_p0 ++ st_LL_ccc6_p1 ++ st_LL_ccc6_p2 ++ st_LL_ccc6_p3 ++ st_LL_ccc6_p4 ++ st_LL_ccc6_p5 ++ st_LL_ccc6_p6 ++ st_LL_ccc6_p7 ++ st_LL_ccc6_p8 ++ st_LL_ccc6_p9
def st_LL_ccc6 : List (List Int) × Nat := (st_LL_ccc6_M, 555844624213144)
private theorem cert_LL_ccc6_s0 :
    bsCheckConv80Slice (bsPrepC2 true 24 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 0 (st_LL_ccc6).1 461725744462849 = true := by decide +kernel
private theorem cert_LL_ccc6_s1 :
    bsCheckConv80Slice (bsPrepC2 true 24 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 16 (st_LL_ccc6).1 13044473039 = true := by decide +kernel
private theorem cert_LL_ccc6_s2 :
    bsCheckConv80Slice (bsPrepC2 true 24 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 32 (st_LL_ccc6).1 347630650 = true := by decide +kernel
private theorem cert_LL_ccc6_s3 :
    bsCheckConv80Slice (bsPrepC2 true 24 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 48 (st_LL_ccc6).1 46295352 = true := by decide +kernel
private theorem cert_LL_ccc6_s4 :
    bsCheckConv80Slice (bsPrepC2 true 24 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 64 (st_LL_ccc6).1 288428 = true := by decide +kernel
private theorem cert_LL_ccc6_sj :
    bsCheckConv80Join (bsPrepC2 true 24 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) st_LL_ccc6 461725744462849 13044473039 347630650 46295352 288428 = true := by decide +kernel

theorem cert_LL_ccc6 :
    bTube2DEq (fStageC2Chunk true 24 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      st_LL_ccc6 = true :=
  cert_fStageC2Chunk_split5 true 24 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs st_LL_ccc6
    461725744462849 13044473039 347630650 46295352 288428 cert_LL_ccc6_s0 cert_LL_ccc6_s1 cert_LL_ccc6_s2 cert_LL_ccc6_s3 cert_LL_ccc6_s4 cert_LL_ccc6_sj

end TruthMines.UnconditionalPrimeGaps

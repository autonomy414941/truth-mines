module

public import TruthMines.Results.UnitDistanceDensity15D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 2 for `ℝ¹⁵` (`[1248390, 20902154] / 65536`) -/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity15D

def band2Start : Nat := 1248390
def band2End : Nat := 20902154

def band2Part1 : List Nat := [412, 455, 502, 554, 612, 677, 748, 827, 915, 1013, 1122, 1243, 1377, 1526, 1691, 1875, 2079, 2305, 2555, 2831, 3134, 3467, 4418, 4939, 5501, 6098, 6717, 7340, 9059, 9761, 10324, 10691, 12048, 11580, 12097, 11110, 10110, 10070, 9107, 8344, 7792, 8162, 8029, 8032, 8149, 9252, 9839, 10562, 12307, 13162, 13842, 15417, 15628, 16820, 16854, 18263, 18822, 20817, 21069]
def band2Part2 : List Nat := [20889, 19533, 16888, 15579, 14618, 15325, 16157, 19779, 24601, 31639, 32476, 25427, 18567, 13490, 11524, 11508, 12518, 17339, 25623, 39067, 40700, 27146, 16315, 10309, 7136, 6932, 7103, 10115, 16538, 29126, 51163, 41110, 22705, 12456, 6830, 3698, 2021, 1139, 711, 649, 649, 973, 1696, 3085, 5687, 10549, 20142, 39046, 60525, 31733, 16153, 8372, 4323, 2257, 1218, 747, 747, 781, 1308]
def band2Part3 : List Nat := [2440, 4682, 9206, 18215, 37510, 69721, 32587, 15908, 8385, 5595, 5658, 7612, 14173, 29190, 68511, 44718, 20684, 10970, 9414, 9443, 16329, 34924, 83066, 33306, 16183, 11154, 11168, 17631, 38106, 83512, 31862, 15832, 14963, 15240, 30338, 85258, 40088, 18488, 14595, 14708, 27589, 76845, 49460, 21018, 14107, 14155, 24437, 64356, 62494, 24068, 13908, 13889, 20988, 51343, 77320, 26644, 13937, 13926, 18442]
def band2Part4 : List Nat := [43296, 87672, 27935, 13732, 13631, 16235, 36851, 96325, 28685, 13412, 13289, 14008, 30835, 104675, 29315, 13130, 9547, 9611, 18092, 46458, 85657, 25871, 11513, 7582, 7593, 13309, 31422, 105076, 28024, 11944, 6264, 6259, 8311, 18113, 48728, 83784, 24762, 10532, 5149, 5144, 5723, 12151, 29504, 108412, 27605, 11402, 5130, 2883, 2883, 4310, 9367, 22238, 71034, 60948, 20583, 8673, 3838, 1935, 1936]
def band2Part5 : List Nat := [2360, 5020, 11545, 28539, 110885, 27124, 11079, 4790, 2182, 1322, 1321, 2176, 4788, 11098, 27351, 112975, 27102, 11062, 4814, 2297, 2296, 2384, 5060, 11688, 29057, 111046, 26736, 10919, 4831, 2564, 2564, 3586, 7800, 18441, 52942, 81233, 23405, 9742, 4457, 3156, 3157, 5943, 13590, 34830, 104110, 25683, 10590, 4872, 3826, 3835, 7633, 17812, 50275, 84870, 23700, 9870, 4684, 4678, 5075]
def band2Part6 : List Nat := [10980, 26901, 115803, 26383, 10835, 5058, 5051, 5236, 11336, 27993, 114730, 26035, 10702, 5011, 5005, 5290, 11490, 28453, 114303, 25879, 10627, 4957, 4959, 5186, 11274, 27875, 115338, 25849, 10574, 4895, 4889, 4962, 10779, 26559, 117452, 25876, 10561, 4827, 3993, 3997, 8211, 19521, 59546, 75595, 22125, 9179, 4253, 4255, 4363, 9488, 23063, 86334, 50371, 17668, 7461, 3563, 3563, 4065, 8871]
def band2Part7 : List Nat := [21460, 72537, 62708, 20098, 8356, 3806, 2958, 2959, 5944, 13868, 36498, 104225, 24513, 9954, 4369, 2421, 2421, 3773, 8442, 20472, 66115, 69219, 21027, 8644, 3812, 2155, 2156, 3455, 7748, 18691, 56343, 79740, 22362, 9125, 3964, 2042, 2043, 2843, 6282, 14956, 40551, 99179, 23969, 9696, 4170, 2027, 2027, 2465, 5395, 12774, 33180, 109377, 24517, 9883, 4231, 2008, 2011, 2274, 4965]
def band2Part8 : List Nat := [11721, 29949, 114098, 24722, 9939, 4249, 2000, 1999, 2205, 4812, 11354, 28869, 115765, 24756, 9951, 4251, 2008, 2008, 2250, 4915, 11609, 29686, 114800, 24591, 9891, 4234, 2030, 2030, 2392, 5246, 12431, 32206, 111247, 24386, 9820, 4220, 2071, 2071, 2620, 5772, 13736, 36459, 105426, 24016, 9681, 4181, 2125, 2125, 2916, 6467, 15483, 42796, 96987, 23514, 9510, 4129, 2196, 2197, 3276]

def band2Widths : List Nat :=
  band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6 ++ band2Part7 ++ band2Part8

private theorem band2_part1_ok :
    checkBandChain15D cert15D 1248390 2136494 band2Part1 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band2_part2_ok :
    checkBandChain15D cert15D 2136494 3989374 band2Part2 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band2_part3_ok :
    checkBandChain15D cert15D 3989374 7349972 band2Part3 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band2_part4_ok :
    checkBandChain15D cert15D 7349972 10594624 band2Part4 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band2_part5_ok :
    checkBandChain15D cert15D 10594624 13080164 band2Part5 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band2_part6_ok :
    checkBandChain15D cert15D 13080164 15978960 band2Part6 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band2_part7_ok :
    checkBandChain15D cert15D 15978960 18437366 band2Part7 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band2_part8_ok :
    checkBandChain15D cert15D 18437366 20902154 band2Part8 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

theorem band2_ok :
    checkBandChain15D cert15D band2Start band2End band2Widths = true :=
  (checkBandChain15D_append cert15D 1248390 18437366 20902154 (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6 ++ band2Part7) band2Part8 (checkBandChain15D_append cert15D 1248390 15978960 18437366 (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6) band2Part7 (checkBandChain15D_append cert15D 1248390 13080164 15978960 (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5) band2Part6 (checkBandChain15D_append cert15D 1248390 10594624 13080164 (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4) band2Part5 (checkBandChain15D_append cert15D 1248390 7349972 10594624 (band2Part1 ++ band2Part2 ++ band2Part3) band2Part4 (checkBandChain15D_append cert15D 1248390 3989374 7349972 (band2Part1 ++ band2Part2) band2Part3 (checkBandChain15D_append cert15D 1248390 2136494 3989374 (band2Part1) band2Part2 band2_part1_ok band2_part2_ok) band2_part3_ok) band2_part4_ok) band2_part5_ok) band2_part6_ok) band2_part7_ok) band2_part8_ok)

end TruthMines.Results.UnitDistanceDensity15D

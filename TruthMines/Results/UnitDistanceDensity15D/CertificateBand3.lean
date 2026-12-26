module

public import TruthMines.Results.UnitDistanceDensity15D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 3 for `ℝ¹⁵` (`[20902154, 42640230] / 65536`) -/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity15D

def band3Start : Nat := 20902154
def band3End : Nat := 42640230

def band3Part1 : List Nat := [7326, 17703, 52143, 85459, 22597, 9184, 4023, 2288, 2291, 3746, 8477, 20734, 69906, 66407, 20354, 8357, 3729, 2486, 2486, 4670, 10795, 27228, 119044, 24524, 9881, 4334, 2537, 2537, 4292, 9775, 24308, 119526, 27169, 10805, 4708, 2647, 2646, 4289, 9728, 24152, 117785, 28444, 11238, 4886, 2727, 2727, 4381, 9935, 24730, 123119, 24541, 9886, 4376, 2796, 2797, 5120, 11838, 30387, 114842]
def band3Part2 : List Nat := [24143, 9748, 4325, 2856, 2857, 5354, 12446, 32281, 112130, 24017, 9701, 4309, 2876, 2879, 5439, 12661, 32975, 111171, 23967, 9672, 4296, 2864, 2866, 5413, 12601, 32829, 111516, 23908, 9651, 4278, 2823, 2825, 5301, 12323, 31954, 112817, 23938, 9656, 4271, 2762, 2763, 5118, 11872, 30543, 114912, 23993, 9671, 4266, 2693, 2694, 4902, 11334, 28912, 117354, 24066, 9683, 4261, 2621, 2622]
def band3Part3 : List Nat := [4677, 10776, 27286, 119829, 24128, 9703, 4254, 2553, 2554, 4459, 10238, 25728, 122294, 24134, 9699, 4242, 2493, 2495, 4272, 9783, 24430, 124300, 24186, 9705, 4236, 2442, 2440, 4099, 9360, 23251, 103099, 39163, 14459, 6079, 2875, 2874, 3373, 7473, 18141, 54986, 83044, 22058, 8936, 3920, 2352, 2352, 4112, 9442, 23515, 111232, 33467, 12775, 5411, 2629, 2627, 3333, 7417, 18007, 54429]
def band3Part4 : List Nat := [83748, 22109, 8945, 3912, 2293, 2293, 3926, 8986, 22260, 87189, 51619, 17484, 7224, 3253, 2646, 2647, 5517, 13081, 34605, 109517, 23545, 9458, 4106, 2287, 2288, 3704, 8423, 20731, 71787, 65445, 19957, 8147, 3601, 2317, 2317, 4294, 9947, 24985, 123828, 23965, 9603, 4163, 2307, 2308, 3717, 8450, 20819, 72517, 64767, 19850, 8110, 3591, 2374, 2374, 4482, 10426, 26379, 121825, 23844]
def band3Part5 : List Nat := [9561, 4155, 2347, 2347, 3871, 8832, 21856, 82957, 55350, 18221, 7501, 3374, 2795, 2797, 5877, 13991, 37780, 105286, 23286, 9362, 4088, 2410, 2411, 4164, 9562, 23902, 125694, 23928, 9593, 4184, 2453, 2454, 4218, 9688, 24245, 125255, 23870, 9569, 4184, 2504, 2505, 4393, 10121, 25480, 123376, 23816, 9554, 4185, 2560, 2561, 4578, 10582, 26837, 121334, 23758, 9537, 4188, 2624, 2625]
def band3Part6 : List Nat := [4786, 11108, 28391, 119061, 23656, 9504, 4185, 2700, 2701, 5034, 11730, 30285, 116243, 23584, 9477, 4186, 2786, 2787, 5306, 12417, 32473, 113098, 23460, 9438, 4180, 2889, 2891, 5629, 13248, 35195, 109178, 23338, 9399, 4175, 3005, 3009, 5988, 14166, 38379, 104708, 23186, 9342, 4165, 3156, 3158, 6438, 15331, 42767, 98817, 22908, 9249, 4139, 3380, 3383, 7102, 17077, 50165, 89372, 22375]
def band3Part7 : List Nat := [9061, 4080, 4075, 4087, 9088, 22486, 93027, 47338, 16492, 6894, 3347, 3345, 4311, 9674, 24136, 125827, 23724, 9541, 4271, 3569, 3572, 7566, 18295, 56241, 82256, 21794, 8857, 4029, 4025, 4232, 9422, 23419, 118019, 29386, 11468, 4998, 3064, 3066, 5515, 12841, 33817, 111364, 23337, 9406, 4235, 4232, 4271, 9509, 23655, 126683, 23694, 9534, 4282, 4143, 4149, 9169, 22703, 97475, 43973]
def band3Part8 : List Nat := [15670, 6591, 3300, 3299, 4571, 10326, 26022, 123096, 23576, 9491, 4265, 4261, 4272, 9515, 23680, 126726, 23652, 9513, 4270, 3993, 3998, 8764, 21572, 80903, 57541, 18570, 7673, 3616, 3615, 4317, 9660, 24115, 126064, 23631, 9502, 4255, 3683, 3688, 7912, 19249, 61863, 76109, 21174, 8618, 3928, 3925, 4174, 9304, 23111, 109841, 35073, 13220, 5644, 3009, 3010, 4654, 10617, 26932, 121784]

def band3Widths : List Nat :=
  band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5 ++ band3Part6 ++ band3Part7 ++ band3Part8

private theorem band3_part1_ok :
    checkBandChain15D cert15D 20902154 23693846 band3Part1 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band3_part2_ok :
    checkBandChain15D cert15D 23693846 26251804 band3Part2 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band3_part3_ok :
    checkBandChain15D cert15D 26251804 28887056 band3Part3 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band3_part4_ok :
    checkBandChain15D cert15D 28887056 31567640 band3Part4 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band3_part5_ok :
    checkBandChain15D cert15D 31567640 34076712 band3Part5 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band3_part6_ok :
    checkBandChain15D cert15D 34076712 36923278 band3Part6 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band3_part7_ok :
    checkBandChain15D cert15D 36923278 39783416 band3Part7 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band3_part8_ok :
    checkBandChain15D cert15D 39783416 42640230 band3Part8 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

theorem band3_ok :
    checkBandChain15D cert15D band3Start band3End band3Widths = true :=
  (checkBandChain15D_append cert15D 20902154 39783416 42640230 (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5 ++ band3Part6 ++ band3Part7) band3Part8 (checkBandChain15D_append cert15D 20902154 36923278 39783416 (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5 ++ band3Part6) band3Part7 (checkBandChain15D_append cert15D 20902154 34076712 36923278 (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5) band3Part6 (checkBandChain15D_append cert15D 20902154 31567640 34076712 (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4) band3Part5 (checkBandChain15D_append cert15D 20902154 28887056 31567640 (band3Part1 ++ band3Part2 ++ band3Part3) band3Part4 (checkBandChain15D_append cert15D 20902154 26251804 28887056 (band3Part1 ++ band3Part2) band3Part3 (checkBandChain15D_append cert15D 20902154 23693846 26251804 (band3Part1) band3Part2 band3_part1_ok band3_part2_ok) band3_part3_ok) band3_part4_ok) band3_part5_ok) band3_part6_ok) band3_part7_ok) band3_part8_ok)

end TruthMines.Results.UnitDistanceDensity15D

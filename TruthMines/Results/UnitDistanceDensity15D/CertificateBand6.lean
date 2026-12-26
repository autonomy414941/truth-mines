module

public import TruthMines.Results.UnitDistanceDensity15D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 6 for `ℝ¹⁵` (`[90080108, 114376580] / 65536`) -/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity15D

def band6Start : Nat := 90080108
def band6End : Nat := 114376580

def band6Part1 : List Nat := [5517, 12502, 32728, 114044, 22966, 9308, 4419, 4416, 5532, 12538, 32843, 113871, 22965, 9308, 4422, 4419, 5547, 12575, 32958, 113698, 22966, 9308, 4426, 4423, 5563, 12614, 33083, 113509, 22965, 9310, 4429, 4425, 5577, 12647, 33197, 113361, 22953, 9306, 4431, 4428, 5593, 12688, 33326, 113168, 22951, 9307, 4435, 4433, 5611, 12730, 33463, 112963, 22952, 9307, 4439, 4435, 5627, 12769, 33597]
def band6Part2 : List Nat := [112785, 22939, 9304, 4441, 4438, 5643, 12807, 33720, 112600, 22939, 9305, 4445, 4442, 5661, 12853, 33866, 112383, 22938, 9305, 4449, 4446, 5679, 12896, 34007, 112174, 22936, 9306, 4453, 4450, 5696, 12937, 34150, 111983, 22924, 9303, 4455, 4452, 5713, 12980, 34288, 111778, 22922, 9304, 4460, 4457, 5732, 13026, 34439, 111555, 22921, 9303, 4464, 4461, 5750, 13070, 34592, 111350, 22909, 9301]
def band6Part3 : List Nat := [4466, 4463, 5768, 13113, 34735, 111139, 22907, 9301, 4471, 4467, 5787, 13160, 34888, 110913, 22906, 9301, 4475, 4472, 5806, 13206, 35041, 110688, 22904, 9302, 4479, 4476, 5825, 13253, 35206, 110467, 22890, 9299, 4482, 4479, 5843, 13299, 35357, 110245, 22888, 9300, 4486, 4484, 5863, 13347, 35518, 110009, 22887, 9299, 4491, 4488, 5882, 13393, 35682, 109790, 22874, 9296, 4494, 4491, 5902]
def band6Part4 : List Nat := [13441, 35844, 109553, 22871, 9297, 4499, 4495, 5922, 13492, 36013, 109307, 22870, 9296, 4503, 4499, 5941, 13539, 36172, 109091, 22857, 9294, 4506, 4503, 5961, 13588, 36350, 108838, 22853, 9294, 4510, 4507, 5980, 13636, 36510, 108605, 22850, 9294, 4515, 4513, 6001, 13687, 36685, 108352, 22848, 9293, 4520, 4516, 6020, 13734, 36856, 108124, 22835, 9291, 4523, 4520, 6041, 13785, 37033, 107869]
def band6Part5 : List Nat := [22831, 9291, 4527, 4524, 6060, 13833, 37195, 107635, 22829, 9290, 4532, 4529, 6081, 13885, 37375, 107392, 22815, 9288, 4535, 4532, 6101, 13934, 37557, 107135, 22811, 9288, 4540, 4536, 6121, 13985, 37732, 106884, 22807, 9288, 4544, 4542, 6143, 14038, 37919, 106617, 22804, 9287, 4549, 4546, 6163, 14088, 38105, 106371, 22790, 9284, 4552, 4549, 6183, 14137, 38277, 106125, 22786, 9284, 4557]
def band6Part6 : List Nat := [4553, 6203, 14188, 38455, 105872, 22783, 9283, 4562, 4558, 6225, 14242, 38649, 105611, 22769, 9280, 4565, 4562, 6246, 14294, 38844, 105339, 22763, 9280, 4570, 4566, 6265, 14344, 39020, 105090, 22759, 9279, 4574, 4572, 6287, 14398, 39214, 104817, 22754, 9278, 4579, 4576, 6307, 14448, 39405, 104566, 22740, 9275, 4583, 4579, 6328, 14500, 39594, 104300, 22735, 9275, 4587, 4584, 6349, 14554]
def band6Part7 : List Nat := [39788, 104028, 22730, 9273, 4591, 4589, 6369, 14603, 39967, 103790, 22717, 9270, 4595, 4592, 6390, 14655, 40168, 103514, 22710, 9270, 4600, 4596, 6410, 14708, 40361, 103245, 22704, 9269, 4604, 4601, 6431, 14758, 40547, 102999, 22692, 9264, 4608, 4606, 6454, 14816, 40773, 102690, 22684, 9264, 4613, 4610, 6476, 14871, 40979, 102404, 22677, 9263, 4618, 4615, 6497, 14926, 41181, 102125, 22671]
def band6Part8 : List Nat := [9262, 4622, 4620, 6520, 14982, 41394, 101844, 22656, 9257, 4627, 4624, 6542, 15037, 41613, 101547, 22648, 9257, 4631, 4629, 6564, 15095, 41830, 101250, 22639, 9256, 4637, 4634, 6589, 15157, 42066, 100939, 22624, 9251, 4641, 4638, 6613, 15216, 42305, 100617, 22615, 9250, 4646, 4644, 6637, 15278, 42544, 100292, 22606, 9248, 4652, 4649, 6663, 15345, 42802, 99943, 22595, 9246, 4658, 4655]

def band6Widths : List Nat :=
  band6Part1 ++ band6Part2 ++ band6Part3 ++ band6Part4 ++ band6Part5 ++ band6Part6 ++ band6Part7 ++ band6Part8

private theorem band6_part1_ok :
    checkBandChain15D cert15D 90080108 93066690 band6Part1 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band6_part2_ok :
    checkBandChain15D cert15D 93066690 96239260 band6Part2 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band6_part3_ok :
    checkBandChain15D cert15D 96239260 99151546 band6Part3 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band6_part4_ok :
    checkBandChain15D cert15D 99151546 102351830 band6Part4 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band6_part5_ok :
    checkBandChain15D cert15D 102351830 105307706 band6Part5 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band6_part6_ok :
    checkBandChain15D cert15D 105307706 108241260 band6Part6 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band6_part7_ok :
    checkBandChain15D cert15D 108241260 111456898 band6Part7 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band6_part8_ok :
    checkBandChain15D cert15D 111456898 114376580 band6Part8 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

theorem band6_ok :
    checkBandChain15D cert15D band6Start band6End band6Widths = true :=
  (checkBandChain15D_append cert15D 90080108 111456898 114376580 (band6Part1 ++ band6Part2 ++ band6Part3 ++ band6Part4 ++ band6Part5 ++ band6Part6 ++ band6Part7) band6Part8 (checkBandChain15D_append cert15D 90080108 108241260 111456898 (band6Part1 ++ band6Part2 ++ band6Part3 ++ band6Part4 ++ band6Part5 ++ band6Part6) band6Part7 (checkBandChain15D_append cert15D 90080108 105307706 108241260 (band6Part1 ++ band6Part2 ++ band6Part3 ++ band6Part4 ++ band6Part5) band6Part6 (checkBandChain15D_append cert15D 90080108 102351830 105307706 (band6Part1 ++ band6Part2 ++ band6Part3 ++ band6Part4) band6Part5 (checkBandChain15D_append cert15D 90080108 99151546 102351830 (band6Part1 ++ band6Part2 ++ band6Part3) band6Part4 (checkBandChain15D_append cert15D 90080108 96239260 99151546 (band6Part1 ++ band6Part2) band6Part3 (checkBandChain15D_append cert15D 90080108 93066690 96239260 (band6Part1) band6Part2 band6_part1_ok band6_part2_ok) band6_part3_ok) band6_part4_ok) band6_part5_ok) band6_part6_ok) band6_part7_ok) band6_part8_ok)

end TruthMines.Results.UnitDistanceDensity15D

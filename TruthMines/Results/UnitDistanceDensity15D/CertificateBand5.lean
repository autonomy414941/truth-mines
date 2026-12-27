module

public import TruthMines.Results.UnitDistanceDensity15D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 5 for `ℝ¹⁵` (`[65786014, 90080108] / 65536`) -/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity15D

def band5Start : Nat := 65786014
def band5End : Nat := 90080108

def band5Part1 : List Nat := [6400, 14657, 40091, 103363, 22819, 9319, 4610, 4608, 6361, 14558, 39724, 103864, 22838, 9321, 4602, 4599, 6320, 14456, 39365, 104385, 22840, 9320, 4591, 4589, 6277, 14349, 38975, 104922, 22856, 9323, 4582, 4579, 6231, 14238, 38567, 105486, 22873, 9326, 4572, 4571, 6186, 14125, 38163, 106069, 22878, 9323, 4561, 4559, 6140, 14012, 37775, 106616, 22893, 9327, 4551, 4548, 6092, 13892, 37352]
def band5Part2 : List Nat := [107207, 22910, 9329, 4542, 4539, 6047, 13782, 36961, 107755, 22927, 9330, 4533, 4529, 6001, 13669, 36568, 108332, 22927, 9329, 4521, 4518, 5957, 13560, 36206, 108849, 22940, 9331, 4512, 4509, 5911, 13451, 35827, 109386, 22954, 9333, 4504, 4501, 5871, 13351, 35488, 109868, 22968, 9333, 4495, 4492, 5829, 13248, 35151, 110377, 22966, 9331, 4485, 4481, 5789, 13150, 34822, 110847, 22977, 9332]
def band5Part3 : List Nat := [4477, 4474, 5751, 13059, 34513, 111290, 22989, 9332, 4470, 4467, 5715, 12972, 34224, 111705, 22998, 9335, 4463, 4459, 5680, 12887, 33954, 112122, 22993, 9331, 4454, 4450, 5646, 12807, 33686, 112508, 23002, 9332, 4448, 4445, 5617, 12735, 33450, 112848, 23012, 9331, 4443, 4439, 5589, 12667, 33239, 113181, 23004, 9328, 4435, 4432, 5560, 12597, 33011, 113510, 23012, 9330, 4430, 4426, 5536]
def band5Part4 : List Nat := [12540, 32822, 113784, 23020, 9329, 4426, 4422, 5513, 12485, 32644, 114041, 23026, 9331, 4421, 4417, 5491, 12431, 32480, 114307, 23017, 9327, 4416, 4411, 5471, 12385, 32329, 114525, 23023, 9327, 4412, 4409, 5454, 12343, 32194, 114720, 23030, 9327, 4409, 4405, 5437, 12302, 32063, 114909, 23035, 9329, 4406, 4401, 5421, 12264, 31950, 115100, 23025, 9325, 4401, 4397, 5408, 12234, 31850, 115244]
def band5Part5 : List Nat := [23031, 9324, 4399, 4396, 5398, 12210, 31773, 115353, 23035, 9326, 4396, 4394, 5387, 12183, 31696, 115490, 23024, 9322, 4393, 4390, 5377, 12161, 31622, 115596, 23027, 9323, 4392, 4390, 5372, 12147, 31578, 115657, 23032, 9322, 4391, 4388, 5365, 12130, 31523, 115734, 23035, 9324, 4390, 4387, 5359, 12116, 31487, 115811, 23024, 9320, 4388, 4385, 5356, 12112, 31469, 115833, 23028, 9319, 4388]
def band5Part6 : List Nat := [4385, 5355, 12108, 31456, 115848, 23030, 9321, 4387, 4384, 5352, 12100, 31439, 115895, 23019, 9317, 4386, 4383, 5352, 12102, 31441, 115888, 23021, 9317, 4387, 4383, 5353, 12103, 31443, 115880, 23025, 9318, 4387, 4384, 5355, 12108, 31458, 115854, 23026, 9319, 4388, 4384, 5357, 12112, 31479, 115844, 23014, 9316, 4387, 4384, 5360, 12122, 31506, 115800, 23017, 9315, 4388, 4386, 5366, 12135]
def band5Part7 : List Nat := [31546, 115736, 23018, 9316, 4390, 4387, 5371, 12147, 31591, 115690, 23006, 9313, 4390, 4386, 5376, 12159, 31628, 115631, 23007, 9314, 4391, 4388, 5383, 12177, 31680, 115549, 23010, 9314, 4393, 4390, 5391, 12196, 31739, 115457, 23011, 9315, 4395, 4391, 5399, 12215, 31806, 115378, 22999, 9312, 4395, 4392, 5408, 12238, 31875, 115271, 22999, 9313, 4398, 4395, 5419, 12264, 31956, 115147, 23001]
def band5Part8 : List Nat := [9313, 4400, 4397, 5429, 12288, 32040, 115043, 22989, 9310, 4401, 4398, 5441, 12317, 32131, 114904, 22988, 9311, 4404, 4401, 5453, 12347, 32223, 114764, 22990, 9311, 4406, 4404, 5465, 12375, 32312, 114628, 22990, 9312, 4409, 4406, 5476, 12402, 32405, 114510, 22978, 9309, 4411, 4408, 5490, 12438, 32516, 114342, 22977, 9310, 4414, 4411, 5503, 12468, 32611, 114197, 22979, 9310, 4417, 4414]

def band5Widths : List Nat :=
  band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5 ++ band5Part6 ++ band5Part7 ++ band5Part8

private theorem band5_part1_ok :
    checkBandChain15D cert15D 65786014 68782792 band5Part1 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band5_part2_ok :
    checkBandChain15D cert15D 68782792 71944068 band5Part2 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band5_part3_ok :
    checkBandChain15D cert15D 71944068 74855268 band5Part3 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band5_part4_ok :
    checkBandChain15D cert15D 74855268 78055998 band5Part4 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band5_part5_ok :
    checkBandChain15D cert15D 78055998 81011954 band5Part5 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band5_part6_ok :
    checkBandChain15D cert15D 81011954 83938212 band5Part6 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band5_part7_ok :
    checkBandChain15D cert15D 83938212 87161316 band5Part7 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band5_part8_ok :
    checkBandChain15D cert15D 87161316 90080108 band5Part8 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

theorem band5_ok :
    checkBandChain15D cert15D band5Start band5End band5Widths = true :=
  (checkBandChain15D_append cert15D 65786014 87161316 90080108 (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5 ++ band5Part6 ++ band5Part7) band5Part8 (checkBandChain15D_append cert15D 65786014 83938212 87161316 (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5 ++ band5Part6) band5Part7 (checkBandChain15D_append cert15D 65786014 81011954 83938212 (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5) band5Part6 (checkBandChain15D_append cert15D 65786014 78055998 81011954 (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4) band5Part5 (checkBandChain15D_append cert15D 65786014 74855268 78055998 (band5Part1 ++ band5Part2 ++ band5Part3) band5Part4 (checkBandChain15D_append cert15D 65786014 71944068 74855268 (band5Part1 ++ band5Part2) band5Part3 (checkBandChain15D_append cert15D 65786014 68782792 71944068 (band5Part1) band5Part2 band5_part1_ok band5_part2_ok) band5_part3_ok) band5_part4_ok) band5_part5_ok) band5_part6_ok) band5_part7_ok) band5_part8_ok)

end TruthMines.Results.UnitDistanceDensity15D

module

public import TruthMines.Results.UnitDistanceDensity15D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 4 for `ℝ¹⁵` (`[42640230, 65786014] / 65536`) -/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity15D

def band4Start : Nat := 42640230
def band4End : Nat := 65786014

def band4Part1 : List Nat := [23502, 9446, 4211, 3314, 3317, 6884, 16525, 47805, 92588, 22454, 9071, 4063, 3543, 3546, 7622, 18508, 57640, 80833, 21607, 8759, 3941, 3936, 3961, 8818, 21790, 83967, 54963, 18049, 7450, 3463, 3461, 3953, 8824, 21826, 84402, 54591, 17978, 7416, 3439, 3437, 3894, 8689, 21456, 80205, 58261, 18655, 7665, 3516, 3513, 3823, 8520, 20998, 75522, 62518, 19362, 7925, 3598, 3596, 3762]
def band4Part2 : List Nat := [8376, 20610, 72054, 65807, 19852, 8104, 3655, 3652, 3714, 8265, 20322, 69679, 68130, 20175, 8217, 3690, 3473, 3477, 7629, 18598, 58292, 80168, 21509, 8701, 3866, 2856, 2858, 5777, 13709, 36951, 107205, 23030, 9247, 4068, 2682, 2684, 5100, 11950, 31108, 115679, 23247, 9324, 4097, 2668, 2669, 5033, 11779, 30564, 116490, 23268, 9328, 4101, 2679, 2681, 5067, 11864, 30830, 116095, 23260]
def band4Part3 : List Nat := [9327, 4102, 2705, 2707, 5147, 12066, 31481, 115176, 23215, 9314, 4103, 2752, 2753, 5292, 12439, 32669, 113425, 23177, 9303, 4105, 2818, 2819, 5493, 12949, 34342, 110989, 23123, 9283, 4107, 2910, 2912, 5774, 13668, 36810, 107502, 23006, 9248, 4103, 3046, 3048, 6181, 14720, 40616, 102214, 22833, 9190, 4095, 3256, 3259, 6803, 16348, 47163, 93609, 22433, 9049, 4059, 3947, 3952, 8761]
def band4Part4 : List Nat := [21644, 82829, 56092, 18243, 7531, 3542, 3540, 4231, 9483, 23660, 127194, 23433, 9417, 4224, 4220, 4247, 9481, 23646, 127229, 23437, 9425, 4245, 4241, 4355, 9729, 24335, 126203, 23399, 9415, 4262, 4257, 4466, 9985, 25056, 125087, 23384, 9419, 4283, 4277, 4580, 10249, 25819, 123918, 23369, 9420, 4305, 4299, 4697, 10523, 26605, 122751, 23332, 9411, 4324, 4320, 4819, 10808, 27436, 121481]
def band4Part5 : List Nat := [23315, 9414, 4347, 4343, 4939, 11089, 28279, 120207, 23297, 9415, 4371, 4367, 5060, 11378, 29140, 118942, 23255, 9409, 4392, 4390, 5183, 11669, 30024, 117614, 23238, 9408, 4416, 4412, 5300, 11948, 30885, 116329, 23218, 9409, 4439, 4435, 5416, 12225, 31765, 115063, 23176, 9402, 4460, 4456, 5529, 12501, 32637, 113779, 23156, 9399, 4483, 4479, 5642, 12773, 33515, 112494, 23132, 9398, 4504]
def band4Part6 : List Nat := [4500, 5746, 13025, 34355, 111311, 23089, 9390, 4523, 4519, 5848, 13278, 35192, 110103, 23064, 9387, 4542, 4539, 5943, 13509, 35973, 108985, 23041, 9382, 4561, 4558, 6034, 13733, 36757, 107905, 22997, 9373, 4577, 4573, 6119, 13943, 37488, 106871, 22971, 9369, 4592, 4589, 6194, 14133, 38151, 105940, 22949, 9363, 4605, 4604, 6266, 14309, 38780, 105087, 22909, 9353, 4618, 4615, 6330, 14470]
def band4Part7 : List Nat := [39381, 104260, 22885, 9349, 4628, 4626, 6384, 14608, 39880, 103570, 22865, 9345, 4637, 4635, 6432, 14726, 40315, 102996, 22834, 9334, 4644, 4641, 6473, 14830, 40721, 102446, 22817, 9331, 4650, 4647, 6505, 14909, 41018, 102039, 22804, 9328, 4654, 4651, 6526, 14967, 41229, 101750, 22798, 9324, 4656, 4655, 6545, 15012, 41398, 101541, 22776, 9317, 4657, 4654, 6553, 15033, 41496, 101413, 22772]
def band4Part8 : List Nat := [9318, 4656, 4653, 6553, 15038, 41507, 101396, 22772, 9317, 4655, 4652, 6549, 15026, 41459, 101480, 22764, 9311, 4651, 4648, 6540, 15003, 41390, 101578, 22768, 9313, 4646, 4643, 6521, 14955, 41206, 101825, 22777, 9314, 4641, 4638, 6496, 14896, 40975, 102135, 22788, 9317, 4634, 4634, 6469, 14826, 40712, 102513, 22790, 9312, 4627, 4624, 6437, 14746, 40429, 102903, 22803, 9316, 4619, 4616]

def band4Widths : List Nat :=
  band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5 ++ band4Part6 ++ band4Part7 ++ band4Part8

private theorem band4_part1_ok :
    checkBandChain15D cert15D 42640230 45200992 band4Part1 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band4_part2_ok :
    checkBandChain15D cert15D 45200992 48040918 band4Part2 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band4_part3_ok :
    checkBandChain15D cert15D 48040918 50572310 band4Part3 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band4_part4_ok :
    checkBandChain15D cert15D 50572310 53759534 band4Part4 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band4_part5_ok :
    checkBandChain15D cert15D 53759534 56716854 band4Part5 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band4_part6_ok :
    checkBandChain15D cert15D 56716854 59650714 band4Part6 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band4_part7_ok :
    checkBandChain15D cert15D 59650714 62866454 band4Part7 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band4_part8_ok :
    checkBandChain15D cert15D 62866454 65786014 band4Part8 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

theorem band4_ok :
    checkBandChain15D cert15D band4Start band4End band4Widths = true :=
  (checkBandChain15D_append cert15D 42640230 62866454 65786014 (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5 ++ band4Part6 ++ band4Part7) band4Part8 (checkBandChain15D_append cert15D 42640230 59650714 62866454 (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5 ++ band4Part6) band4Part7 (checkBandChain15D_append cert15D 42640230 56716854 59650714 (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5) band4Part6 (checkBandChain15D_append cert15D 42640230 53759534 56716854 (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4) band4Part5 (checkBandChain15D_append cert15D 42640230 50572310 53759534 (band4Part1 ++ band4Part2 ++ band4Part3) band4Part4 (checkBandChain15D_append cert15D 42640230 48040918 50572310 (band4Part1 ++ band4Part2) band4Part3 (checkBandChain15D_append cert15D 42640230 45200992 48040918 (band4Part1) band4Part2 band4_part1_ok band4_part2_ok) band4_part3_ok) band4_part4_ok) band4_part5_ok) band4_part6_ok) band4_part7_ok) band4_part8_ok)

end TruthMines.Results.UnitDistanceDensity15D

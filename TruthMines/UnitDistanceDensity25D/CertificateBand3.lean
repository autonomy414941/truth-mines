import TruthMines.UnitDistanceDensity25D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 3 of 10 for `ℝ²⁵` (`[1136850, 1370974] / 65536`) -/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

def band3Start : Nat := 1136850
def band3End : Nat := 1370974

private def band3Part1 : List Nat := [33, 34, 34, 34, 34, 35, 35, 35, 35, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 46, 46, 48, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 52, 52, 53, 53, 53, 54, 54, 55, 55, 56, 56, 56, 57, 57, 58, 58]
private def band3Part2 : List Nat := [59, 59, 60, 60, 60, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 74, 75, 75, 76, 77, 77, 78, 78, 79, 80, 80, 81, 81, 81, 82, 82, 83, 84, 84, 85, 86, 86, 86, 87, 87, 88, 89, 89, 90, 91, 91, 91, 92, 93, 93, 94]
private def band3Part3 : List Nat := [95, 95, 95, 96, 97, 98, 98, 98, 99, 100, 100, 101, 101, 102, 103, 103, 104, 104, 105, 106, 106, 107, 107, 108, 109, 109, 109, 110, 111, 111, 112, 113, 114, 114, 114, 115, 116, 116, 117, 117, 118, 119, 119, 120, 121, 121, 121, 122, 123, 123, 124, 124, 125, 126, 126, 127, 127, 128, 129, 129, 130, 130, 131, 131, 132, 133, 133, 134, 134, 135, 136]
private def band3Part4 : List Nat := [136, 137, 137, 138, 138, 139, 139, 140, 140, 141, 141, 142, 143, 143, 144, 144, 145, 145, 146, 147, 147, 147, 148, 148, 149, 149, 150, 150, 151, 151, 152, 152, 153, 153, 215, 216, 217, 218, 219, 220, 221, 222, 223, 223, 224, 225, 226, 226, 227, 228, 229, 230, 230, 231, 232, 233, 233, 234, 234, 235, 236, 237, 237, 238, 238, 239, 240, 240, 241, 241]
private def band3Part5 : List Nat := [242, 242, 243, 243, 244, 244, 245, 245, 246, 246, 246, 247, 247, 247, 248, 248, 248, 249, 249, 249, 250, 250, 250, 250, 251, 251, 251, 251, 251, 252, 252, 252, 252, 252, 252, 252, 252, 252, 253, 253, 253, 253, 253, 253, 253, 253, 253, 252, 252, 252, 252, 252, 252, 252, 252, 252, 252, 251, 251, 251, 251, 251, 250, 250, 250, 250, 250, 249, 249, 249, 249]
private def band3Part6 : List Nat := [248, 248, 248, 247, 247, 247, 246, 246, 246, 245, 245, 245, 244, 244, 244, 243, 243, 242, 242, 241, 241, 241, 240, 240, 239, 239, 238, 238, 340, 339, 338, 337, 336, 334, 334, 332, 332, 330, 329, 328, 327, 326, 325, 324, 323, 322, 320, 319, 318, 317, 315, 315, 313, 312, 311, 310, 308, 307, 306, 304, 303, 302, 301, 300, 298, 297, 296, 294, 293, 292]
private def band3Part7 : List Nat := [291, 289, 288, 287, 286, 284, 283, 282, 281, 280, 278, 277, 275, 274, 273, 272, 270, 269, 268, 267, 265, 264, 263, 262, 260, 259, 258, 257, 256, 254, 253, 252, 251, 249, 248, 247, 246, 244, 243, 242, 240, 240, 239, 237, 236, 235, 233, 232, 232, 230, 229, 228, 226, 226, 224, 223, 222, 221, 220, 219, 218, 217, 215, 214, 213, 212, 211, 210, 209, 208]
private def band3Part8 : List Nat := [207, 206, 205, 204, 203, 202, 200, 200, 198, 198, 273, 271, 269, 268, 266, 264, 262, 260, 258, 256, 254, 252, 251, 249, 248, 246, 244, 242, 240, 239, 237, 235, 234, 232, 230, 229, 227, 226, 224, 222, 220, 220, 218, 216, 214, 213, 211, 210, 209, 207, 206, 204, 203, 202, 200, 199, 197, 196, 195, 193, 192, 190, 189, 188, 187, 186, 184, 183, 181, 181, 179]
private def band3Part9 : List Nat := [178, 177, 175, 174, 174, 172, 171, 169, 168, 167, 167, 165, 164, 163, 161, 161, 160, 159, 157, 156, 156, 155, 154, 152, 151, 150, 150, 149, 147, 146, 145, 145, 144, 143, 142, 141, 139, 139, 138, 137, 136, 135, 135, 134, 133, 132, 131, 130, 130, 129, 128, 127, 126, 125, 125, 124, 123, 122, 121, 121, 120, 119, 118, 117, 117, 116, 116, 115, 114, 113]
private def band3Part10 : List Nat := [113, 112, 111, 110, 109, 109, 109, 108, 107, 106, 105, 105, 105, 104, 103, 102, 102, 102, 101, 100, 99, 99, 98, 98, 97, 97, 96, 95, 95, 95, 94, 93, 92, 92, 91, 91, 90, 90, 89, 88, 88, 88, 87, 87, 86, 85, 85, 85, 84, 84, 83, 82, 82, 82, 81, 81, 80, 80, 79, 79, 79, 78, 77, 77, 76, 76, 76, 75, 75, 74, 74]

def band3Widths : List Nat :=
  band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5 ++ band3Part6 ++ band3Part7 ++ band3Part8 ++ band3Part9 ++ band3Part10

private theorem band3_part1_ok :
    checkBandChain25D cert25D 1136850 1143082 band3Part1 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band3_part2_ok :
    checkBandChain25D cert25D 1143082 1153610 band3Part2 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band3_part3_ok :
    checkBandChain25D cert25D 1153610 1169942 band3Part3 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band3_part4_ok :
    checkBandChain25D cert25D 1169942 1196308 band3Part4 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band3_part5_ok :
    checkBandChain25D cert25D 1196308 1231786 band3Part5 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band3_part6_ok :
    checkBandChain25D cert25D 1231786 1272034 band3Part6 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band3_part7_ok :
    checkBandChain25D cert25D 1272034 1306766 band3Part7 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band3_part8_ok :
    checkBandChain25D cert25D 1306766 1337974 band3Part8 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band3_part9_ok :
    checkBandChain25D cert25D 1337974 1357960 band3Part9 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band3_part10_ok :
    checkBandChain25D cert25D 1357960 1370974 band3Part10 = true :=
  checkBandChain25D_of_fast (by decide +kernel)

theorem band3_ok :
    checkBandChain25D cert25D band3Start band3End band3Widths = true :=
  checkBandChain25D_append cert25D 1136850 1357960 1370974
    (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5 ++ band3Part6 ++ band3Part7 ++ band3Part8 ++ band3Part9) band3Part10
    (checkBandChain25D_append cert25D 1136850 1337974 1357960
    (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5 ++ band3Part6 ++ band3Part7 ++ band3Part8) band3Part9
    (checkBandChain25D_append cert25D 1136850 1306766 1337974
    (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5 ++ band3Part6 ++ band3Part7) band3Part8
    (checkBandChain25D_append cert25D 1136850 1272034 1306766
    (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5 ++ band3Part6) band3Part7
    (checkBandChain25D_append cert25D 1136850 1231786 1272034
    (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5) band3Part6
    (checkBandChain25D_append cert25D 1136850 1196308 1231786
    (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4) band3Part5
    (checkBandChain25D_append cert25D 1136850 1169942 1196308
    (band3Part1 ++ band3Part2 ++ band3Part3) band3Part4
    (checkBandChain25D_append cert25D 1136850 1153610 1169942
    (band3Part1 ++ band3Part2) band3Part3
    (checkBandChain25D_append cert25D 1136850 1143082 1153610
    (band3Part1) band3Part2
    (band3_part1_ok) band3_part2_ok) band3_part3_ok) band3_part4_ok) band3_part5_ok) band3_part6_ok) band3_part7_ok) band3_part8_ok) band3_part9_ok) band3_part10_ok

end TruthMines.UnitDistanceDensity25D

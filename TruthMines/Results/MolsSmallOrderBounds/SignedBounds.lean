module

public import TruthMines.Results.MolsSmallOrderBounds.LinearProjection

/-!
# 16 mutually orthogonal Latin squares at orders of the form 16q + 1

Each certificate consists of a projection and 18 labels. The projection
for q = 79 works unchanged for every larger prime in the list except 83.
See SignedBounds.md for the comparison with the Handbook table.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MolsSmallOrderBounds.Signed

private def projection59 : LinearProjection where
  rows := ![(3, 12, 22, 19), (0, 16, 1, 30), (5, 0, 0, 0), (24, 19, 5, 3),
           (30, 9, 10, 2), (23, 17, 29, 16), (26, 2, 30, 15), (29, 4, 19, 29),
           (9, 5, 4, 24), (14, 10, 18, 8), (27, 27, 20, 13), (4, 22, 31, 12),
           (11, 21, 12, 6), (21, 15, 2, 26), (6, 29, 24, 17), (13, 30, 28, 9),
           (12, 6, 21, 5), (31, 24, 7, 28)]
  mask := ![1, 1, 2, 9, 22, 7, 7, 2, 31, 13, 31, 23, 1, 25, 22, 16, 18, 15]

set_option maxHeartbeats 4000000 in
theorem maxMOLS_945_ge_16_aux : 16 ≤ maxMOLS 945 := by
  let : Fact (Nat.Prime 59) := ⟨by decide +kernel⟩
  exact projection59.lower_bound_of_check (q := 59) (by decide)
    ![23, 26, 28, 20, 29, 11, 3, 22, 1, 27, 24, 7, 2, 16, 18, 9, 15, 17] (by decide +kernel)

private def projection71 : Projection where
  slope := ![20, 0, 5, 9, 7, 1, 24, 22, 15, 8, 4, 11, 17, 25, 28, 16, 12, 29]
  mask := ![2, 24, 13, 18, 7, 11, 12, 30, 7, 3, 3, 22, 5, 13, 1, 14, 3, 25]

private def projection79 : Projection where
  slope := ![2, 21, 15, 31, 5, 26, 16, 7, 27, 28, 24, 6, 17, 9, 22, 25, 23, 10]
  mask := ![27, 1, 2, 6, 26, 29, 29, 23, 22, 27, 23, 26, 8, 16, 15, 7, 10, 29]

private def projection83 : Projection where
  slope := ![7, 21, 14, 12, 19, 30, 8, 3, 17, 4, 11, 2, 13, 28, 6, 15, 24, 18]
  mask := ![29, 6, 18, 9, 3, 16, 29, 17, 26, 10, 28, 1, 2, 30, 8, 25, 28, 12]

theorem maxMOLS_1137_ge_16_aux : 16 ≤ maxMOLS 1137 := by
  let : Fact (Nat.Prime 71) := ⟨by decide +kernel⟩
  exact projection71.lower_bound_of_check (q := 71) (by decide)
    ![6, 16, 33, 28, 10, 1, 27, 22, 13, 30, 24, 19, 29, 26, 4, 21, 34, 20] (by decide +kernel)

theorem maxMOLS_1265_ge_16_aux : 16 ≤ maxMOLS 1265 := by
  let : Fact (Nat.Prime 79) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 79) (by decide)
    ![30, 33, 14, 11, 12, 10, 17, 19, 23, 34, 35, 37, 29, 2, 1, 8, 25, 26] (by decide +kernel)

theorem maxMOLS_1329_ge_16_aux : 16 ≤ maxMOLS 1329 := by
  let : Fact (Nat.Prime 83) := ⟨by decide +kernel⟩
  exact projection83.lower_bound_of_check (q := 83) (by decide)
    ![29, 2, 23, 1, 6, 28, 31, 7, 24, 5, 34, 25, 17, 9, 38, 18, 40, 33] (by decide +kernel)

theorem maxMOLS_1713_ge_16_aux : 16 ≤ maxMOLS 1713 := by
  let : Fact (Nat.Prime 107) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 107) (by decide)
    ![29, 53, 20, 52, 7, 21, 23, 43, 50, 22, 11, 35, 25, 49, 1, 8, 17, 37] (by decide +kernel)

theorem maxMOLS_2097_ge_16_aux : 16 ≤ maxMOLS 2097 := by
  let : Fact (Nat.Prime 131) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 131) (by decide)
    ![33, 39, 22, 15, 47, 6, 61, 34, 13, 57, 10, 7, 31, 58, 1, 5, 27, 17] (by decide +kernel)

theorem maxMOLS_2673_ge_16_aux : 16 ≤ maxMOLS 2673 := by
  let : Fact (Nat.Prime 167) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 167) (by decide)
    ![6, 45, 67, 74, 52, 2, 17, 7, 75, 65, 83, 72, 8, 56, 1, 11, 4, 12] (by decide +kernel)

theorem maxMOLS_2865_ge_16_aux : 16 ≤ maxMOLS 2865 := by
  let : Fact (Nat.Prime 179) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 179) (by decide)
    ![32, 49, 8, 3, 27, 2, 34, 13, 38, 19, 44, 28, 67, 11, 1, 74, 68, 89] (by decide +kernel)

theorem maxMOLS_3185_ge_16_aux : 16 ≤ maxMOLS 3185 := by
  let : Fact (Nat.Prime 199) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 199) (by decide)
    ![11, 85, 53, 5, 57, 3, 15, 52, 37, 88, 98, 9, 75, 26, 1, 58, 69, 39] (by decide +kernel)

theorem maxMOLS_3377_ge_16_aux : 16 ≤ maxMOLS 3377 := by
  let : Fact (Nat.Prime 211) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 211) (by decide)
    ![59, 38, 23, 71, 104, 5, 90, 73, 2, 86, 39, 9, 89, 13, 1, 18, 64, 8] (by decide +kernel)

theorem maxMOLS_3633_ge_16_aux : 16 ≤ maxMOLS 3633 := by
  let : Fact (Nat.Prime 227) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 227) (by decide)
    ![56, 113, 9, 25, 28, 2, 27, 7, 82, 13, 21, 20, 95, 15, 1, 6, 4, 54] (by decide +kernel)

theorem maxMOLS_3825_ge_16_aux : 16 ≤ maxMOLS 3825 := by
  let : Fact (Nat.Prime 239) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 239) (by decide)
    ![6, 60, 43, 80, 85, 2, 30, 5, 25, 68, 71, 3, 28, 55, 1, 48, 44, 12] (by decide +kernel)

theorem maxMOLS_4209_ge_16_aux : 16 ≤ maxMOLS 4209 := by
  let : Fact (Nat.Prime 263) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 263) (by decide)
    ![4, 28, 109, 130, 41, 2, 51, 56, 88, 96, 128, 6, 47, 11, 1, 42, 40, 30] (by decide +kernel)

theorem maxMOLS_4529_ge_16_aux : 16 ≤ maxMOLS 4529 := by
  let : Fact (Nat.Prime 283) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 283) (by decide)
    ![2, 9, 133, 76, 81, 4, 96, 123, 15, 30, 67, 5, 62, 16, 1, 33, 11, 42] (by decide +kernel)

theorem maxMOLS_4977_ge_16_aux : 16 ≤ maxMOLS 4977 := by
  let : Fact (Nat.Prime 311) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 311) (by decide)
    ![10, 21, 83, 37, 30, 2, 137, 13, 91, 105, 22, 3, 25, 16, 1, 133, 12, 139] (by decide +kernel)

theorem maxMOLS_5553_ge_16_aux : 16 ≤ maxMOLS 5553 := by
  let : Fact (Nat.Prime 347) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 347) (by decide)
    ![14, 96, 166, 90, 41, 2, 39, 7, 100, 162, 122, 11, 10, 135, 1, 5, 50, 53] (by decide +kernel)

theorem maxMOLS_5745_ge_16_aux : 16 ≤ maxMOLS 5745 := by
  let : Fact (Nat.Prime 359) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 359) (by decide)
    ![6, 37, 34, 114, 77, 2, 104, 5, 108, 11, 39, 3, 99, 25, 1, 15, 8, 12] (by decide +kernel)

theorem maxMOLS_5873_ge_16_aux : 16 ≤ maxMOLS 5873 := by
  let : Fact (Nat.Prime 367) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 367) (by decide)
    ![2, 42, 148, 83, 88, 3, 23, 15, 7, 16, 168, 150, 62, 172, 1, 40, 95, 152] (by decide +kernel)

theorem maxMOLS_6897_ge_16_aux : 16 ≤ maxMOLS 6897 := by
  let : Fact (Nat.Prime 431) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 431) (by decide)
    ![6, 30, 88, 51, 17, 2, 109, 5, 50, 44, 38, 175, 9, 129, 1, 68, 76, 165] (by decide +kernel)

theorem maxMOLS_9393_ge_16_aux : 16 ≤ maxMOLS 9393 := by
  let : Fact (Nat.Prime 587) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 587) (by decide)
    ![5, 257, 6, 151, 164, 2, 19, 8, 20, 62, 178, 14, 282, 49, 1, 223, 233, 41] (by decide +kernel)

theorem maxMOLS_9585_ge_16_aux : 16 ≤ maxMOLS 9585 := by
  let : Fact (Nat.Prime 599) := ⟨by decide +kernel⟩
  exact projection79.lower_bound_of_check (q := 599) (by decide)
    ![15, 71, 157, 222, 152, 2, 3, 5, 20, 218, 44, 18, 19, 80, 1, 262, 119, 229] (by decide +kernel)

end TruthMines.Results.MolsSmallOrderBounds.Signed

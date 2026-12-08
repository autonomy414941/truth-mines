module

public import TruthMines.ChowdhuryArcMatrixRankSeparation.NineOrbitData

/-! # Exhaustive coverage of the normalized nine-element frames

The first free column partitions the search. Each branch is checked against
its consecutive slice of the ordered list of orbit certificates.
-/

@[expose] public section

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def remaining (p : List NinePoint) : List (List NinePoint) :=
  (extend p).flatMap fun q => (extend q).flatMap extend

private def keys := nineOrbits.map NineOrbit.key

private def chunk (offset size : ℕ) := (keys.drop offset).take size

private theorem first_column : extend [(1,1)] = [
  [(1,1), (2,3)], [(1,1), (2,4)], [(1,1), (2,5)],
  [(1,1), (2,6)], [(1,1), (2,7)], [(1,1), (2,8)],
  [(1,1), (3,2)], [(1,1), (3,4)], [(1,1), (3,5)],
  [(1,1), (3,6)], [(1,1), (3,7)], [(1,1), (3,8)],
  [(1,1), (4,2)], [(1,1), (4,3)], [(1,1), (4,5)],
  [(1,1), (4,6)], [(1,1), (4,7)], [(1,1), (4,8)],
  [(1,1), (5,2)], [(1,1), (5,3)], [(1,1), (5,4)],
  [(1,1), (5,6)], [(1,1), (5,7)], [(1,1), (5,8)],
  [(1,1), (6,2)], [(1,1), (6,3)], [(1,1), (6,4)],
  [(1,1), (6,5)], [(1,1), (6,7)], [(1,1), (6,8)],
  [(1,1), (7,2)], [(1,1), (7,3)], [(1,1), (7,4)],
  [(1,1), (7,5)], [(1,1), (7,6)], [(1,1), (7,8)],
  [(1,1), (8,2)], [(1,1), (8,3)], [(1,1), (8,4)],
  [(1,1), (8,5)], [(1,1), (8,6)], [(1,1), (8,7)]] := by decide +kernel

private theorem branch_2_3 : remaining [(1,1), (2,3)] = chunk 0 30 := by decide +kernel
private theorem branch_2_4 : remaining [(1,1), (2,4)] = chunk 30 30 := by decide +kernel
private theorem branch_2_5 : remaining [(1,1), (2,5)] = chunk 60 30 := by decide +kernel
private theorem branch_2_6 : remaining [(1,1), (2,6)] = chunk 90 30 := by decide +kernel
private theorem branch_2_7 : remaining [(1,1), (2,7)] = chunk 120 30 := by decide +kernel
private theorem branch_2_8 : remaining [(1,1), (2,8)] = chunk 150 30 := by decide +kernel
private theorem branch_3_2 : remaining [(1,1), (3,2)] = chunk 180 14 := by decide +kernel
private theorem branch_3_4 : remaining [(1,1), (3,4)] = chunk 194 15 := by decide +kernel
private theorem branch_3_5 : remaining [(1,1), (3,5)] = chunk 209 15 := by decide +kernel
private theorem branch_3_6 : remaining [(1,1), (3,6)] = chunk 224 13 := by decide +kernel
private theorem branch_3_7 : remaining [(1,1), (3,7)] = chunk 237 20 := by decide +kernel
private theorem branch_3_8 : remaining [(1,1), (3,8)] = chunk 257 13 := by decide +kernel
private theorem branch_4_2 : remaining [(1,1), (4,2)] = chunk 270 6 := by decide +kernel
private theorem branch_4_3 : remaining [(1,1), (4,3)] = chunk 276 4 := by decide +kernel
private theorem branch_4_5 : remaining [(1,1), (4,5)] = chunk 280 8 := by decide +kernel
private theorem branch_4_6 : remaining [(1,1), (4,6)] = chunk 288 7 := by decide +kernel
private theorem branch_4_7 : remaining [(1,1), (4,7)] = chunk 295 6 := by decide +kernel
private theorem branch_4_8 : remaining [(1,1), (4,8)] = chunk 301 5 := by decide +kernel
private theorem branch_5_2 : remaining [(1,1), (5,2)] = chunk 306 3 := by decide +kernel
private theorem branch_5_3 : remaining [(1,1), (5,3)] = chunk 309 1 := by decide +kernel
private theorem branch_5_4 : remaining [(1,1), (5,4)] = chunk 310 2 := by decide +kernel
private theorem branch_5_6 : remaining [(1,1), (5,6)] = chunk 312 1 := by decide +kernel
private theorem branch_5_7 : remaining [(1,1), (5,7)] = chunk 313 1 := by decide +kernel
private theorem branch_5_8 : remaining [(1,1), (5,8)] = chunk 314 1 := by decide +kernel
private theorem branch_6_2 : remaining [(1,1), (6,2)] = [] := by decide +kernel
private theorem branch_6_3 : remaining [(1,1), (6,3)] = [] := by decide +kernel
private theorem branch_6_4 : remaining [(1,1), (6,4)] = [] := by decide +kernel
private theorem branch_6_5 : remaining [(1,1), (6,5)] = [] := by decide +kernel
private theorem branch_6_7 : remaining [(1,1), (6,7)] = [] := by decide +kernel
private theorem branch_6_8 : remaining [(1,1), (6,8)] = [] := by decide +kernel
private theorem branch_7_2 : remaining [(1,1), (7,2)] = [] := by decide +kernel
private theorem branch_7_3 : remaining [(1,1), (7,3)] = [] := by decide +kernel
private theorem branch_7_4 : remaining [(1,1), (7,4)] = [] := by decide +kernel
private theorem branch_7_5 : remaining [(1,1), (7,5)] = [] := by decide +kernel
private theorem branch_7_6 : remaining [(1,1), (7,6)] = [] := by decide +kernel
private theorem branch_7_8 : remaining [(1,1), (7,8)] = [] := by decide +kernel
private theorem branch_8_2 : remaining [(1,1), (8,2)] = [] := by decide +kernel
private theorem branch_8_3 : remaining [(1,1), (8,3)] = [] := by decide +kernel
private theorem branch_8_4 : remaining [(1,1), (8,4)] = [] := by decide +kernel
private theorem branch_8_5 : remaining [(1,1), (8,5)] = [] := by decide +kernel
private theorem branch_8_6 : remaining [(1,1), (8,6)] = [] := by decide +kernel
private theorem branch_8_7 : remaining [(1,1), (8,7)] = [] := by decide +kernel

private theorem combined :
    chunk 0 30 ++
    chunk 30 30 ++
    chunk 60 30 ++
    chunk 90 30 ++
    chunk 120 30 ++
    chunk 150 30 ++
    chunk 180 14 ++
    chunk 194 15 ++
    chunk 209 15 ++
    chunk 224 13 ++
    chunk 237 20 ++
    chunk 257 13 ++
    chunk 270 6 ++
    chunk 276 4 ++
    chunk 280 8 ++
    chunk 288 7 ++
    chunk 295 6 ++
    chunk 301 5 ++
    chunk 306 3 ++
    chunk 309 1 ++
    chunk 310 2 ++
    chunk 312 1 ++
    chunk 313 1 ++
    chunk 314 1 ++
    [] = keys := by decide +kernel

/-- The normalized census coincides in order with the keys of the projective orbit certificates. -/
theorem nineCensus_eq_orbitKeys : nineCensus = nineOrbits.map NineOrbit.key := by
  have h : nineCensus = (extend [(1,1)]).flatMap remaining := by
    simp [nineCensus, prefixes, List.flatMap_assoc]
    rfl
  rw [h, first_column]
  simp only [List.flatMap_cons, List.flatMap_nil,
    branch_2_3, branch_2_4, branch_2_5, branch_2_6, branch_2_7, branch_2_8,
    branch_3_2, branch_3_4, branch_3_5, branch_3_6, branch_3_7, branch_3_8,
    branch_4_2, branch_4_3, branch_4_5, branch_4_6, branch_4_7, branch_4_8,
    branch_5_2, branch_5_3, branch_5_4, branch_5_6, branch_5_7, branch_5_8,
    branch_6_2, branch_6_3, branch_6_4, branch_6_5, branch_6_7, branch_6_8,
    branch_7_2, branch_7_3, branch_7_4, branch_7_5, branch_7_6, branch_7_8,
    branch_8_2, branch_8_3, branch_8_4, branch_8_5, branch_8_6, branch_8_7, List.nil_append]
  exact combined

end TruthMines.ChowdhuryArcMatrixRankSeparation

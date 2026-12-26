module

public import TruthMines.Results.AmpleObstruction.Constraints

/-!
# A forced value

The implications follow a closed walk of length fourteen through masks
of size three and four. At each mask, two incompatible bits are excluded
by direct checks against the two seven-coordinate classes. Crossing to
the next mask reverses the value at the changed coordinate.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

theorem central_gap : Gap secondClassᶜ firstClass (word 7) :=
  gap_of_witness 7 0 (by decide +kernel)

set_option maxHeartbeats 2400000 in
theorem forced {p : Row Point → Row Point} (h : Relative secondClassᶜ firstClass p) :
    p (word 7) none = false := by
  by_contra hn
  have a0 : p (word 7) none = true := by simpa using hn
  have g7 := gap_of_witness 7 0 (by decide +kernel)
  have g71 := gap_of_witness 71 0 (by decide +kernel)
  have g67 := gap_of_witness 67 0 (by decide +kernel)
  have g83 := gap_of_witness 83 40 (by decide +kernel)
  have g81 := gap_of_witness 81 0 (by decide +kernel)
  have g113 := gap_of_witness 113 8 (by decide +kernel)
  have g112 := gap_of_witness 112 96 (by decide +kernel)
  have g120 := gap_of_witness 120 8 (by decide +kernel)
  have g56 := gap_of_witness 56 40 (by decide +kernel)
  have g60 := gap_of_witness 60 72 (by decide +kernel)
  have g44 := gap_of_witness 44 8 (by decide +kernel)
  have g46 := gap_of_witness 46 66 (by decide +kernel)
  have g14 := gap_of_witness 14 8 (by decide +kernel)
  have g15 := gap_of_witness 15 0 (by decide +kernel)
  have b0 := force h 7 none true (some (true, 2)) false g7
    (by decide +kernel) a0
  have a1 := across h 7 71 (some (true, 2)) false g7 g71
    (by decide +kernel) b0
  have b1 := force h 71 (some (true, 2)) true (some (false, 2)) false g71
    (by decide +kernel) a1
  have a2 := across h 71 67 (some (false, 2)) false g71 g67
    (by decide +kernel) b1
  have b2 := force h 67 (some (false, 2)) true (some (true, 0)) false g67
    (by decide +kernel) a2
  have a3 := across h 67 83 (some (true, 0)) false g67 g83
    (by decide +kernel) b2
  have b3 := force h 83 (some (true, 0)) true (some (false, 1)) false g83
    (by decide +kernel) a3
  have a4 := across h 83 81 (some (false, 1)) false g83 g81
    (by decide +kernel) b3
  have b4 := force h 81 (some (false, 1)) true (some (true, 1)) true g81
    (by decide +kernel) a4
  have a5 := across h 81 113 (some (true, 1)) true g81 g113
    (by decide +kernel) b4
  have b5 := force h 113 (some (true, 1)) false (some (false, 0)) false g113
    (by decide +kernel) a5
  have a6 := across h 113 112 (some (false, 0)) false g113 g112
    (by decide +kernel) b5
  have b6 := force h 112 (some (false, 0)) true none true g112
    (by decide +kernel) a6
  have a7 := across h 112 120 none true g112 g120
    (by decide +kernel) b6
  have b7 := force h 120 none false (some (true, 2)) true g120
    (by decide +kernel) a7
  have a8 := across h 120 56 (some (true, 2)) true g120 g56
    (by decide +kernel) b7
  have b8 := force h 56 (some (true, 2)) false (some (false, 2)) false g56
    (by decide +kernel) a8
  have a9 := across h 56 60 (some (false, 2)) false g56 g60
    (by decide +kernel) b8
  have b9 := force h 60 (some (false, 2)) true (some (true, 0)) false g60
    (by decide +kernel) a9
  have a10 := across h 60 44 (some (true, 0)) false g60 g44
    (by decide +kernel) b9
  have b10 := force h 44 (some (true, 0)) true (some (false, 1)) false g44
    (by decide +kernel) a10
  have a11 := across h 44 46 (some (false, 1)) false g44 g46
    (by decide +kernel) b10
  have b11 := force h 46 (some (false, 1)) true (some (true, 1)) false g46
    (by decide +kernel) a11
  have a12 := across h 46 14 (some (true, 1)) false g46 g14
    (by decide +kernel) b11
  have b12 := force h 14 (some (true, 1)) true (some (false, 0)) false g14
    (by decide +kernel) a12
  have a13 := across h 14 15 (some (false, 0)) false g14 g15
    (by decide +kernel) b12
  have b13 := force h 15 (some (false, 0)) true none true g15
    (by decide +kernel) a13
  have a14 := across h 15 7 none true g15 g7
    (by decide +kernel) b13
  exact hn a14

end TruthMines.Results.AmpleObstruction

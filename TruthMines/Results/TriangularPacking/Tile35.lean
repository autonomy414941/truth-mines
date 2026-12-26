module

public import TruthMines.Results.TriangularPacking.CheckTiles

@[expose] public noncomputable section

namespace TruthMines.Results.TriangularPacking

open Tile

private def rows35 : List (Row 7) :=
  [((0, 1), (0, 1), (0, 1)), ((0, 1), (2, 4), (4, 6)), ((0, 1), (3, 5), (5, 6)),
   ((0, 2), (4, 6), (2, 3)), ((0, 4), (1, 3), (2, 4)), ((0, 4), (1, 6), (5, 6)),
   ((0, 4), (2, 4), (1, 5)), ((0, 6), (0, 5), (2, 3)), ((0, 6), (2, 3), (0, 3)),
   ((0, 6), (5, 6), (1, 4)), ((1, 3), (5, 6), (2, 3)), ((1, 5), (0, 2), (3, 5)),
   ((1, 5), (0, 6), (4, 6)), ((1, 5), (3, 5), (0, 4)), ((1, 6), (1, 4), (2, 3)),
   ((1, 6), (2, 3), (1, 2)), ((1, 6), (4, 6), (0, 5)), ((2, 3), (0, 3), (1, 2)),
   ((2, 3), (1, 2), (0, 3)), ((2, 3), (4, 6), (0, 5)), ((2, 3), (5, 6), (1, 4)),
   ((2, 4), (0, 2), (4, 6)), ((2, 4), (0, 5), (3, 5)), ((2, 4), (3, 5), (0, 6)),
   ((2, 6), (1, 3), (4, 5)), ((2, 6), (1, 4), (1, 6)), ((3, 5), (1, 3), (5, 6)),
   ((3, 5), (1, 4), (2, 4)), ((3, 5), (2, 4), (1, 6)), ((3, 6), (0, 2), (4, 5)),
   ((3, 6), (0, 5), (0, 6)), ((4, 5), (0, 5), (1, 2)), ((4, 5), (1, 4), (0, 3)),
   ((4, 5), (2, 6), (0, 2)), ((4, 5), (3, 6), (1, 3))]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem tile35 : Fits (fun _ _ _ : Fin 7 => True) 35 := by
  exact Fits.mono (certify rows35 (fun _ _ _ => true) (by decide +kernel) (by decide +kernel))
    (fun _ _ _ _ => trivial)

end TruthMines.Results.TriangularPacking

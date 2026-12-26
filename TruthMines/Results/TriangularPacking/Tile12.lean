module

public import TruthMines.Results.TriangularPacking.CheckTiles

@[expose] public noncomputable section

namespace TruthMines.Results.TriangularPacking

open Tile

private def rows12 : List (Row 5) :=
  [((0, 1), (1, 4), (2, 3)), ((0, 1), (2, 4), (0, 1)), ((0, 2), (0, 2), (3, 4)),
   ((0, 2), (1, 3), (0, 4)), ((0, 4), (0, 3), (1, 2)), ((1, 3), (0, 2), (2, 4)),
   ((1, 3), (1, 3), (1, 4)), ((1, 4), (0, 3), (0, 3)), ((2, 3), (0, 4), (0, 1)),
   ((2, 3), (3, 4), (2, 3)), ((2, 4), (1, 2), (1, 2)), ((3, 4), (1, 2), (0, 3))]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem tile12 : Fits (fun x y z : Fin 5 => (face5) x y z = true) 12 := by
  exact certify rows12 (face5) (by decide +kernel) (by decide +kernel)

end TruthMines.Results.TriangularPacking

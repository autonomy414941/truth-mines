module

public import TruthMines.Results.ThreeColorDiagonalRamsey.Statement
import TruthMines.Results.ThreeColorDiagonalRamsey.Main

/-!
# Proofs for Three-Color Diagonal Ramsey Upper Bounds
-/

set_option autoImplicit false

namespace TruthMines.Results.ThreeColorDiagonalRamsey

public theorem three_color_diagonal_ramsey_proved :
    Claim.three_color_diagonal_ramsey_proved :=
  three_color_diagonal_ramsey

end TruthMines.Results.ThreeColorDiagonalRamsey

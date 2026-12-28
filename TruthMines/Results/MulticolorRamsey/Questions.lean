module

public import TruthMines.Results.MulticolorRamsey.Statement

/-!
# Open Thresholds for Multicolor Classical Ramsey Upper Bounds

The sixteen settled implications live in `Statement.lean` and `Solution.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.MulticolorRamsey

/-- **Next Four-Color Threshold (`R(3, 3, 4, 4) ≤ 428`)**:
Does every symmetric `4`-coloring of `K_{428}` contain a monochromatic `K_3` in one of the first
two colors or a monochromatic `K_4` in one of the last two colors? -/
def FourColorTwoTrianglesTwoFoursNextThreshold : Prop :=
  RamseyUpperBound ![3, 3, 4, 4] 428

/-- **Four-Color Diagonal Triangle Next Threshold (`R(3, 3, 3, 3) ≤ 59`)**:
Can the upper bound `R(3, 3, 3, 3) ≤ 60` (Tatarević 2026) be improved to `59`, narrowing the gap
toward Chung's lower bound `51 ≤ R(3, 3, 3, 3)`? -/
def FourColorDiagonalTrianglesBelowSixty : Prop :=
  RamseyUpperBound ![3, 3, 3, 3] 59

end TruthMines.Results.MulticolorRamsey

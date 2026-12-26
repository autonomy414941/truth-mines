module

public import TruthMines.Results.VanDerWaerdenGroupedCharacters.Statement
import TruthMines.Results.VanDerWaerdenGroupedCharacters.Bases
import TruthMines.Results.VanDerWaerdenGroupedCharacters.Blocks
import TruthMines.Results.VanDerWaerdenJacobi.Palettes
import TruthMines.Results.VanDerWaerdenJacobi.Solution

/-!
# Solutions for seven lower bounds for multicolour van der Waerden numbers
-/

namespace TruthMines.Results.VanDerWaerdenGroupedCharacters

open TruthMines.Core.Combinatorics.VanDerWaerden
open VanDerWaerdenJacobi (quintic_20 sextic_27 four_colours_28)

public theorem three_colours_22 : Claim.three_colours_22 :=
  cubic_22.mul_lt_W_of_avoids (by decide) binary_22

public theorem four_colours_22 : Claim.four_colours_22 :=
  quartic_22.mul_lt_W (by decide) three_colours_22

public theorem five_colours_22 : Claim.five_colours_22 :=
  (quintic_20.mono (by decide)).mul_lt_W (by decide) four_colours_22

public theorem six_colours_22 : Claim.six_colours_22 :=
  cubic_22.cubic_pair_lt_W (by decide) four_colours_22

public theorem five_colours_25 : Claim.five_colours_25 := by
  have three := cubic_25.mul_lt_W_of_avoids (by decide) binary_25
  have four := quartic_25.mul_lt_W (by decide) three
  exact quintic_25.mul_lt_W (by decide) four

public theorem five_colours_28 : Claim.five_colours_28 :=
  quintic_28.mul_lt_W (by decide) four_colours_28

public theorem six_colours_28 : Claim.six_colours_28 :=
  (sextic_27.mono (by decide)).mul_lt_W (by decide) five_colours_28

end TruthMines.Results.VanDerWaerdenGroupedCharacters

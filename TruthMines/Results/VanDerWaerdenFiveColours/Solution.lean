module

public import TruthMines.Results.VanDerWaerdenFiveColours.Statement
import TruthMines.Results.VanDerWaerdenFiveColours.Blocks
import TruthMines.Results.VanDerWaerdenFiveColours.Bases
import TruthMines.Results.VanDerWaerden17.Solution

/-!
# Solutions for five-colour van der Waerden lower bounds at lengths 14 through 17
-/

namespace TruthMines.Results.VanDerWaerdenFiveColours

open TruthMines.Core.Combinatorics.VanDerWaerden
open VanDerWaerden17 (four_colours)

public theorem five_colours_14 : Claim.five_colours_14 :=
  block_14.mul_lt_W_of_avoids (by decide) four_colours_14

public theorem five_colours_15 : Claim.five_colours_15 :=
  block_15.mul_lt_W_of_avoids (by decide) four_colours_15

public theorem five_colours_16 : Claim.five_colours_16 :=
  block_16.mul_lt_W_of_avoids (by decide) four_colours_16

public theorem five_colours_17 : Claim.five_colours_17 :=
  block_17.mul_lt_W (by decide) four_colours

end TruthMines.Results.VanDerWaerdenFiveColours

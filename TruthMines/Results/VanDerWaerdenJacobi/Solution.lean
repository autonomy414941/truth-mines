module

public import TruthMines.Results.VanDerWaerdenJacobi.Statement
import TruthMines.Results.VanDerWaerden17.Blocks
import TruthMines.Results.VanDerWaerdenFiveColours.Bases
import TruthMines.Results.VanDerWaerdenFiveColours.Blocks
import TruthMines.Results.VanDerWaerdenJacobi.Certificates
import TruthMines.Results.VanDerWaerdenJacobi.Palettes

/-!
# Solutions for two-prime lower bounds for van der Waerden numbers
-/

namespace TruthMines.Results.VanDerWaerdenJacobi

open TruthMines.Core.Combinatorics.VanDerWaerden
open VanDerWaerden17 (cubic_block quartic_block)
open VanDerWaerdenFiveColours (cubic_block_14 quartic_block_14 block_14 block_17)

public theorem two_colours_14 : Claim.two_colours_14 := Cert.two_colours_14
public theorem two_colours_17 : Claim.two_colours_17 := Cert.two_colours_17
public theorem two_colours_20 : Claim.two_colours_20 := Cert.two_colours_20
public theorem two_colours_24 : Claim.two_colours_24 := Cert.two_colours_24
public theorem two_colours_28 : Claim.two_colours_28 := Cert.two_colours_28

public theorem three_colours_14 : Claim.three_colours_14 :=
  cubic_block_14.mul_lt_W (by decide) two_colours_14

public theorem four_colours_14 : Claim.four_colours_14 :=
  quartic_block_14.mul_lt_W (by decide) three_colours_14

public theorem five_colours_14 : Claim.five_colours_14 :=
  block_14.mul_lt_W (by decide) four_colours_14

public theorem six_colours_14 : Claim.six_colours_14 :=
  cubic_block_14.cubic_pair_lt_W (by decide) four_colours_14

public theorem three_colours_17 : Claim.three_colours_17 :=
  cubic_block.mul_lt_W (by decide) two_colours_17

public theorem four_colours_17 : Claim.four_colours_17 :=
  quartic_block.mul_lt_W (by decide) three_colours_17

public theorem five_colours_17 : Claim.five_colours_17 :=
  block_17.mul_lt_W (by decide) four_colours_17

public theorem six_colours_17 : Claim.six_colours_17 :=
  cubic_block.cubic_pair_lt_W (by decide) four_colours_17

public theorem three_colours_20 : Claim.three_colours_20 :=
  cubic_20.mul_lt_W (by decide) two_colours_20

public theorem four_colours_20 : Claim.four_colours_20 :=
  quartic_20.mul_lt_W (by decide) three_colours_20

public theorem five_colours_20 : Claim.five_colours_20 :=
  quintic_20.mul_lt_W (by decide) four_colours_20

public theorem six_colours_20 : Claim.six_colours_20 :=
  cubic_20.cubic_pair_lt_W (by decide) four_colours_20

public theorem three_colours_24 : Claim.three_colours_24 :=
  cubic_24.mul_lt_W (by decide) two_colours_24

public theorem four_colours_24 : Claim.four_colours_24 :=
  quartic_24.mul_lt_W (by decide) three_colours_24

public theorem five_colours_24 : Claim.five_colours_24 :=
  quintic_24.mul_lt_W (by decide) four_colours_24

public theorem six_colours_24 : Claim.six_colours_24 :=
  cubic_24.cubic_pair_lt_W (by decide) four_colours_24

public theorem three_colours_28 : Claim.three_colours_28 :=
  cubic_28.mul_lt_W (by decide) two_colours_28

public theorem four_colours_28 : Claim.four_colours_28 :=
  quartic_28.mul_lt_W (by decide) three_colours_28

public theorem five_colours_of_four : Claim.five_colours_of_four :=
  fun hk base => (quintic_27.mono hk).mul_lt_W (by decide) base

public theorem six_colours_of_four : Claim.six_colours_of_four :=
  fun hk base => (sextic_27.mono hk).mul_lt_W (by decide) (five_colours_of_four hk base)

public theorem five_colours_28 : Claim.five_colours_28 :=
  five_colours_of_four (by decide) four_colours_28

public theorem six_colours_28 : Claim.six_colours_28 :=
  six_colours_of_four (by decide) four_colours_28

end TruthMines.Results.VanDerWaerdenJacobi

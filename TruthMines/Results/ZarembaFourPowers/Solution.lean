module

public import TruthMines.Results.ZarembaFourPowers.Statement
import TruthMines.Results.ZarembaFourPowers.Main

set_option autoImplicit false

/-!
# Proofs for Hensley's Sharp `4`-Zaremba Bound on `5`-Smooth Cones and Composite Powers
-/

namespace TruthMines.Results.ZarembaFourPowers

public theorem zarembaBounded_five_smooth_cone_four_iff :
    Claim.zarembaBounded_five_smooth_cone_four_iff :=
  fun habc hcone hdisj => zarembaBounded_five_smooth_cone_four_iff_proof habc hcone hdisj

public theorem zarembaBounded_two_pow_mul_three_pow_four_cone_iff :
    Claim.zarembaBounded_two_pow_mul_three_pow_four_cone_iff :=
  fun hab hcone => zarembaBounded_two_pow_mul_three_pow_four_cone_iff_proof hab hcone

public theorem hensley_four_zaremba_composite_powers :
    Claim.hensley_four_zaremba_composite_powers :=
  hensley_four_zaremba_composite_powers_proof

end TruthMines.Results.ZarembaFourPowers

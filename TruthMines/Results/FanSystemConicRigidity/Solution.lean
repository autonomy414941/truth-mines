module

public import TruthMines.Results.FanSystemConicRigidity.Statement
import TruthMines.Results.FanSystemConicRigidity.Main

/-!
# Proofs for Sharp Geometric Rigidity of Fan's System `D_2^{(1)}(H)`
-/

set_option autoImplicit false

namespace TruthMines.Results.FanSystemConicRigidity

open TruthMines.FanSystemConicRigidity

/-- Sharp geometric conic rigidity of Fan's reduced matching system `D_2^{(1)}(H)` on planar
six-arcs over any field with `(2 : K) ≠ 0`, and its exact biconditional conic characterization
in characteristic three. -/
public theorem fanSystemD21ConicRigidity : Claim.fanSystemD21ConicRigidity :=
  ⟨fun _ _ h2 _ hv _ hker hxne => fan_D21_sharp_conic_rigidity h2 hv hker hxne,
   fun _ _ _ _ hv => fan_D21_char_three_exact_characterization hv⟩

end TruthMines.Results.FanSystemConicRigidity

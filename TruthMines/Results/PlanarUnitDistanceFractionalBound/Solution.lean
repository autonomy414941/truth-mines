module

public import TruthMines.Results.PlanarUnitDistanceFractionalBound.Statement
import TruthMines.Results.PlanarUnitDistanceFractionalBound.Main

set_option autoImplicit false

/-!
# Proofs for Small-Order Planar Unit-Distance Fractional Coloring (`|V| ≤ 11`, `n* ≥ 12`)
-/

namespace TruthMines.Results.PlanarUnitDistanceFractionalBound

public theorem planar_udg_hasSevenTwoColoring_of_card_le_11.{u_1} :
    Claim.planar_udg_hasSevenTwoColoring_of_card_le_11.{u_1} :=
  fun G pts hUDG hcard => planar_udg_hasSevenTwoColoring_of_card_le_11_proof G pts hUDG hcard

public theorem planar_udg_chi_f_le_seven_halves_of_card_le_11.{u_1} :
    Claim.planar_udg_chi_f_le_seven_halves_of_card_le_11.{u_1} :=
  fun G pts hUDG hcard => planar_udg_chi_f_le_seven_halves_of_card_le_11_proof G pts hUDG hcard

public theorem induced_planar_udg_chi_f_le_seven_halves_of_card_le_11.{u_1} :
    Claim.induced_planar_udg_chi_f_le_seven_halves_of_card_le_11.{u_1} :=
  fun G pts hUDG hcard =>
    induced_planar_udg_chi_f_le_seven_halves_of_card_le_11_proof G pts hUDG hcard

end TruthMines.Results.PlanarUnitDistanceFractionalBound

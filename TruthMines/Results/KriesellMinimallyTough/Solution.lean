module

public import TruthMines.Results.KriesellMinimallyTough.Statement
import TruthMines.Results.KriesellMinimallyTough.Main
import TruthMines.Results.KriesellMinimallyTough.RegularGraphs

set_option autoImplicit false

namespace TruthMines.Results.KriesellMinimallyTough

public theorem kriesellUniversalSlopeBound_proved :
    Claim.kriesellUniversalSlopeBound_proved :=
  fun _ _ _ _ _ _ hMin => minimally_unit_tough_minDegree_lt hMin

public theorem minimally_unit_tough_minDegree_lt_rat.{u} :
    Claim.minimally_unit_tough_minDegree_lt_rat.{u} :=
  fun _ _ _ _ _ _ hMin => minimally_unit_tough_minDegree_lt_rat_aux hMin

public theorem minimally_unit_tough_strictly_improves_ksv :
    Claim.minimally_unit_tough_strictly_improves_ksv :=
  fun n hLarge => minimally_unit_tough_strictly_improves_ksv_aux n hLarge

public theorem not_isMinimallyUnitTough_of_isRegularOfDegree_three.{u} :
    Claim.not_isMinimallyUnitTough_of_isRegularOfDegree_three.{u} :=
  fun _ _ _ _ _ _ hReg => not_isMinimallyUnitTough_of_isRegularOfDegree_three_aux hReg

public theorem not_isMinimallyUnitTough_of_isRegularOfDegree_four.{u} :
    Claim.not_isMinimallyUnitTough_of_isRegularOfDegree_four.{u} :=
  fun _ _ _ _ _ _ hReg => not_isMinimallyUnitTough_of_isRegularOfDegree_four_aux hReg

public theorem minDegree_eq_two_of_regular_of_isMinimallyUnitTough.{u} :
    Claim.minDegree_eq_two_of_regular_of_isMinimallyUnitTough.{u} :=
  fun _ _ _ _ _ _ hReg hr hCard hMin =>
    minDegree_eq_two_of_regular_of_isMinimallyUnitTough_aux hReg hr hCard hMin

public theorem regular_isMinimallyUnitTough_dichotomy.{u} :
    Claim.regular_isMinimallyUnitTough_dichotomy.{u} :=
  fun _ _ _ _ _ _ hReg hCard hMin =>
    regular_isMinimallyUnitTough_dichotomy_aux hReg hCard hMin

end TruthMines.Results.KriesellMinimallyTough

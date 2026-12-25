module

public import TruthMines.Results.DoubleBroomWeakSaturation.Statement
import TruthMines.Results.DoubleBroomWeakSaturation.Main

set_option autoImplicit false

namespace TruthMines.Results.DoubleBroomWeakSaturation

public theorem not_vasquez_doubleBroom_conjecture :
    Claim.not_vasquez_doubleBroom_conjecture :=
  not_vasquez_doubleBroom_conjecture_aux

public theorem not_vasquez_doubleBroom_conjecture_parametric :
    Claim.not_vasquez_doubleBroom_conjecture_parametric :=
  not_vasquez_doubleBroom_conjecture_parametric_aux

public theorem counterexample_nonPath_doubleBroom :
    Claim.counterexample_nonPath_doubleBroom :=
  counterexample_nonPath_doubleBroom_aux

public theorem doubleBroom_even_not_iso_odd :
    Claim.doubleBroom_even_not_iso_odd :=
  fun hleft hright hhalf => doubleBroom_even_not_iso_odd_aux hleft hright hhalf

public theorem doubleBroom_singleLeaf_even_isTotallyMinimumWeaklySaturated :
    Claim.doubleBroom_singleLeaf_even_isTotallyMinimumWeaklySaturated :=
  fun hright hhalf => doubleBroom_singleLeaf_even_isTotallyMinimumWeaklySaturated_aux hright hhalf

public theorem doubleBroom_isMinimumWeaklySaturated_iff :
    Claim.doubleBroom_isMinimumWeaklySaturated_iff :=
  fun hleft hright hspine => doubleBroom_isMinimumWeaklySaturated_iff_aux hleft hright hspine

public theorem doubleBroomMinimumWeakSaturationClassification :
    Claim.doubleBroomMinimumWeakSaturationClassification :=
  ⟨fun _ _ _ hleft hright hspine => doubleBroom_isMinimumWeaklySaturated_iff_aux hleft hright hspine,
   fun _ _ hright hhalf => doubleBroom_singleLeaf_even_isTotallyMinimumWeaklySaturated_aux hright hhalf⟩

end TruthMines.Results.DoubleBroomWeakSaturation

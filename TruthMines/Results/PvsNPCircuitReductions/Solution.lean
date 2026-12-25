module

public import TruthMines.Results.PvsNPCircuitReductions.Statement
import TruthMines.Results.PvsNPCircuitReductions.ParameterSpaceGateElimination

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PvsNPCircuitReductions

public theorem fourInputsMinusNineDimGeneralCircuitLowerBoundForAffineDispersers_proved :
    Claim.fourInputsMinusNineDimGeneralCircuitLowerBoundForAffineDispersers_proved :=
  fun _ _ hd C _ hdisp hcomp =>
    four_mul_inputs_add_five_unused_add_five_le_of_affineDisperser_aux hd C hdisp hcomp

public theorem four_mul_inputs_add_five_unused_add_five_le_of_affineDisperser :
    Claim.four_mul_inputs_add_five_unused_add_five_le_of_affineDisperser :=
  fun {_ _} hd C {_} hdisp hcomp =>
    four_mul_inputs_add_five_unused_add_five_le_of_affineDisperser_aux hd C hdisp hcomp

public theorem four_mul_inputs_add_five_le_of_affineDisperser :
    Claim.four_mul_inputs_add_five_le_of_affineDisperser :=
  fun {_ _} hd C {_} hdisp hcomp =>
    four_mul_inputs_add_five_le_of_affineDisperser_aux hd C hdisp hcomp

public theorem four_mul_inputs_add_five_le_of_quadraticDisperser :
    Claim.four_mul_inputs_add_five_le_of_quadraticDisperser :=
  fun {_ _} hd C {_} hq hcomp =>
    four_mul_inputs_add_five_le_of_quadraticDisperser_aux hd C hq hcomp

public theorem exists_two_mul_codim_gate_affineDisperser :
    Claim.exists_two_mul_codim_gate_affineDisperser :=
  fun {_ _} hd_lt hd_high => exists_two_mul_codim_gate_affineDisperser_aux hd_lt hd_high

end TruthMines.Results.PvsNPCircuitReductions

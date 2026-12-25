module

public import TruthMines.Results.CoincidingCyclesReset.Statement
import TruthMines.Results.CoincidingCyclesReset.CoefficientTwo
import TruthMines.Results.CoincidingCyclesReset.ResetBound
import TruthMines.Results.CoincidingCyclesReset.CircularExtension
import TruthMines.Results.CoincidingCyclesReset.TwoCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.CoincidingCyclesReset

public theorem coinciding_cycles_reset_threshold_coefficient_two :
    Claim.coinciding_cycles_reset_threshold_coefficient_two :=
  fun {_ _ _ _} A {_} hCC hSync hCard =>
    coinciding_cycles_reset_threshold_coefficient_two_aux A hCC hSync hCard

public theorem exists_pair_routing_word : Claim.exists_pair_routing_word :=
  fun {_ _ _ _} A Γ hCC hCard hProper {_ _ _ _} hpq hrs =>
    exists_pair_routing_word_aux A Γ hCC hCard hProper hpq hrs

public theorem resetThreshold_le_coincidingCycles :
    Claim.resetThreshold_le_coincidingCycles :=
  fun {_ _ _ _} A Γ hSync hCC hCard =>
    resetThreshold_le_coincidingCycles_aux A Γ hSync hCC hCard

public theorem resetThreshold_le_coincidingCycles_of_nonempty :
    Claim.resetThreshold_le_coincidingCycles_of_nonempty :=
  fun {_ _ _ _} A Γ hSync hCC hNe =>
    resetThreshold_le_coincidingCycles_of_nonempty_aux A Γ hSync hCC hNe

public theorem coincidingCycles_bound_lt_ruszil :
    Claim.coincidingCycles_bound_lt_ruszil :=
  fun {_} hn => coincidingCycles_bound_lt_ruszil_aux hn

public theorem circular_resetThreshold_le : Claim.circular_resetThreshold_le :=
  fun {_ _ _ _} A {_} hSync hCirc hCard =>
    circular_resetThreshold_le_aux A hSync hCirc hCard

public theorem twoCycleWitnessAutomaton_valid : Claim.twoCycleWitnessAutomaton_valid :=
  fun n hn => twoCycleWitnessAutomaton_valid_aux n hn

end TruthMines.Results.CoincidingCyclesReset

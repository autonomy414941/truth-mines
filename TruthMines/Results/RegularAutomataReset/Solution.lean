module

public import TruthMines.Results.RegularAutomataReset.Statement
import TruthMines.Results.RegularAutomataReset.Defs
import TruthMines.Results.RegularAutomataReset.ResetBound

/-!
# Proofs of Reset-Threshold Claims for Regular Synchronizing Automata
-/

namespace TruthMines.Results.RegularAutomataReset

public theorem resetThreshold_le_of_isRegularWithBound.{u, v} :
    Claim.resetThreshold_le_of_isRegularWithBound.{u, v} :=
  fun hReg hSync => resetThreshold_le_of_isRegularWithBound_proof hReg hSync

public theorem regular_resetThreshold_le_sum.{u, v} :
    Claim.regular_resetThreshold_le_sum.{u, v} :=
  fun hReg hSync => regular_resetThreshold_le_sum_proof hReg hSync

public theorem regular_resetThreshold_le_harmonic.{u, v} :
    Claim.regular_resetThreshold_le_harmonic.{u, v} :=
  fun hCard hReg hSync => regular_resetThreshold_le_harmonic_proof hCard hReg hSync

public theorem regular_resetThreshold_le_log.{u, v} :
    Claim.regular_resetThreshold_le_log.{u, v} :=
  fun hCard hReg hSync => regular_resetThreshold_le_log_proof hCard hReg hSync

public theorem regular_resetThreshold_lt_log_half.{u, v} :
    Claim.regular_resetThreshold_lt_log_half.{u, v} :=
  fun hCard hReg hSync => regular_resetThreshold_lt_log_half_proof hCard hReg hSync

public theorem regular_resetThreshold_lt_rystsov.{u, v} :
    Claim.regular_resetThreshold_lt_rystsov.{u, v} :=
  fun hCard hReg hSync => regular_resetThreshold_lt_rystsov_proof hCard hReg hSync

public theorem regular_resetThreshold_lt_rystsov_refined.{u, v} :
    Claim.regular_resetThreshold_lt_rystsov_refined.{u, v} :=
  fun hCard hReg hSync => regular_resetThreshold_lt_rystsov_refined_proof hCard hReg hSync

public theorem regular_resetThreshold_le_cerny_of_card_le_three.{u, v} :
    Claim.regular_resetThreshold_le_cerny_of_card_le_three.{u, v} :=
  fun hCard hReg hSync => regular_resetThreshold_le_cerny_of_card_le_three_proof hCard hReg hSync

public theorem cernyAutomaton_isRegular_and_isSynchronizing :
    Claim.cernyAutomaton_isRegular_and_isSynchronizing :=
  fun n hn => cernyAutomaton_isRegular_and_isSynchronizing_proof n hn

end TruthMines.Results.RegularAutomataReset

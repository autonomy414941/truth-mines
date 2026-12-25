module

public import TruthMines.Results.CernyCubicResetBound.Statement
import TruthMines.Results.CernyCubicResetBound.Below7Over48
import TruthMines.Results.CernyCubicResetBound.ExplicitSmallRemainderBound

set_option autoImplicit false

namespace TruthMines.Results.CernyCubicResetBound

public theorem exists_threshold_resetThreshold_le_sub_10_pow_13 :
    Claim.exists_threshold_resetThreshold_le_sub_10_pow_13 :=
  exists_threshold_resetThreshold_le_sub_10_pow_13_aux

public theorem resetThreshold_le_41_over_250 :
    Claim.resetThreshold_le_41_over_250 :=
  fun A hSync => A.resetThreshold_le_41_over_250 hSync

public theorem explicit_bound_lt_borisov_for_all_pos :
    Claim.explicit_bound_lt_borisov_for_all_pos :=
  fun hn => explicit_bound_lt_borisov_for_all_pos_aux hn

public theorem explicit_bound_lt_pin_frankl :
    Claim.explicit_bound_lt_pin_frankl :=
  fun hn => explicit_bound_lt_pin_frankl_aux hn

public theorem explicit_bound_lt_shitov_leading :
    Claim.explicit_bound_lt_shitov_leading :=
  fun hn => explicit_bound_lt_shitov_leading_aux hn

public theorem explicit_bound_lt_hong_leading :
    Claim.explicit_bound_lt_hong_leading :=
  fun hn => explicit_bound_lt_hong_leading_aux hn

public theorem corankGap_le_minCorankLength_add_sub_sourceDefect :
    Claim.corankGap_le_minCorankLength_add_sub_sourceDefect :=
  fun A hSync _ hrPos hrLt => A.corankGap_le_minCorankLength_add_sub_sourceDefect hSync hrPos hrLt

public theorem corankGap_le_minCorankLength_add_nonSingletonDefect :
    Claim.corankGap_le_minCorankLength_add_nonSingletonDefect :=
  fun A hSync _ _ hrPos hrLt hTauLt v hvLen hvCard hSing hGap =>
    A.corankGap_le_minCorankLength_add_nonSingletonDefect hSync hrPos hrLt hTauLt v hvLen hvCard hSing hGap

public theorem sourceExtendedCernyFour_strict_separation :
    Claim.sourceExtendedCernyFour_strict_separation := by
  intro d hdPos
  rcases exists_automaton_strict_sourceDefect_improvement d hdPos with
    ⟨hSync, _, _, hDef, _, _, hExact, hSep, _⟩
  exact ⟨hSync, hDef, hExact, hSep⟩

end TruthMines.Results.CernyCubicResetBound

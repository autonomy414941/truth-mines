/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.SeparatedSubsetSumsHarperBound.Statement
import TruthMines.Results.SeparatedSubsetSumsHarperBound.NotikConjecture

set_option autoImplicit false

namespace TruthMines.Results.SeparatedSubsetSumsHarperBound

public theorem estherNotikConjecture_proved : Claim.estherNotikConjecture_proved :=
  fun _ hn => ⟨notik_conjecture_realSeparatedThreshold_aux hn, fun _ hx => notik_conjecture_real_aux hn hx⟩

public theorem erdosDistinctSubsetSumsStrictHarperThreshold_proved :
    Claim.erdosDistinctSubsetSumsStrictHarperThreshold_proved :=
  fun _ hn => harperH_succ_le_intDistinctSubsetSumMin_aux hn

public theorem notik_conjecture_real : Claim.notik_conjecture_real :=
  fun {_} hn {_} hx => notik_conjecture_real_aux hn hx

public theorem notik_conjecture_realSeparatedThreshold :
    Claim.notik_conjecture_realSeparatedThreshold :=
  fun hn => notik_conjecture_realSeparatedThreshold_aux hn

public theorem erdos_distinct_subset_sums_harper_plus_one :
    Claim.erdos_distinct_subset_sums_harper_plus_one :=
  fun {_} hn {_} ha => erdos_distinct_subset_sums_harper_plus_one_aux hn ha

public theorem harperH_succ_le_intDistinctSubsetSumMin :
    Claim.harperH_succ_le_intDistinctSubsetSumMin :=
  fun hn => harperH_succ_le_intDistinctSubsetSumMin_aux hn

public theorem realSeparatedThreshold_eq_harperH_iff :
    Claim.realSeparatedThreshold_eq_harperH_iff :=
  fun hn => realSeparatedThreshold_eq_harperH_iff_aux hn

public theorem intDistinctSubsetSumMin_eq_harperH_iff :
    Claim.intDistinctSubsetSumMin_eq_harperH_iff :=
  fun hn => intDistinctSubsetSumMin_eq_harperH_iff_aux hn

end TruthMines.Results.SeparatedSubsetSumsHarperBound

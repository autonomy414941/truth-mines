/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.AdditiveEFX.Statement
import TruthMines.Results.AdditiveEFX.MultiplicitySharpness

set_option autoImplicit false

namespace TruthMines.Results.AdditiveEFX

public theorem exists_pos_profile_exact_efx0_count_eq :
    Claim.exists_pos_profile_exact_efx0_count_eq :=
  fun hn hm => exists_pos_profile_exact_efx0_count_eq_aux hn hm

public theorem exists_pos_profile_excess_two_efx0_count_eq :
    Claim.exists_pos_profile_excess_two_efx0_count_eq :=
  fun hn => exists_pos_profile_excess_two_efx0_count_eq_aux hn

end TruthMines.Results.AdditiveEFX

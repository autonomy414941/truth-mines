module

public import TruthMines.Results.OddNearMdsPglCodes.Statement
import TruthMines.Results.OddNearMdsPglCodes.MainTheorems

set_option autoImplicit false

namespace TruthMines.Results.OddNearMdsPglCodes

universe u

public theorem oddPglMonomialNearMdsDim6Classification_proved :
    Claim.oddPglMonomialNearMdsDim6Classification_proved :=
  ⟨fun _ _ _ hodd action code hinv hrank hnmds =>
      odd_pgl_invariant_dim_6_nearMds_unique_aux hodd action code hinv hrank hnmds,
   fun _ _ _ hcard =>
      exists_pgl_invariant_dim_6_nearMds_over_9_aux hcard⟩

public theorem oddPglMonomialNearMdsDim6No4Design_proved :
    Claim.oddPglMonomialNearMdsDim6No4Design_proved :=
  fun _ _ _ hodd action code hinv hrank hnmds wt =>
    odd_pgl_invariant_dim_6_nearMds_no_nontrivial_4_design_aux hodd action code hinv hrank hnmds wt

public theorem odd_pgl_invariant_dim_6_nearMds_unique :
    Claim.odd_pgl_invariant_dim_6_nearMds_unique.{u} :=
  fun hodd action code hinv hrank hnmds =>
    odd_pgl_invariant_dim_6_nearMds_unique_aux hodd action code hinv hrank hnmds

public theorem odd_pgl_invariant_dim_6_nearMds_unique_monomial :
    Claim.odd_pgl_invariant_dim_6_nearMds_unique_monomial.{u} :=
  fun hodd action code hinv hrank hnmds =>
    odd_pgl_invariant_dim_6_nearMds_unique_monomial_aux hodd action code hinv hrank hnmds

public theorem exists_pgl_invariant_dim_6_nearMds_over_9 :
    Claim.exists_pgl_invariant_dim_6_nearMds_over_9.{u} :=
  fun hcard => exists_pgl_invariant_dim_6_nearMds_over_9_aux hcard

public theorem odd_pgl_invariant_dim_6_nearMds_no_nontrivial_4_design :
    Claim.odd_pgl_invariant_dim_6_nearMds_no_nontrivial_4_design.{u} :=
  fun hodd action code hinv hrank hnmds wt =>
    odd_pgl_invariant_dim_6_nearMds_no_nontrivial_4_design_aux hodd action code hinv hrank hnmds wt

end TruthMines.Results.OddNearMdsPglCodes

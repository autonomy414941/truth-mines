module

public import TruthMines.Results.StarTokenGraphDomination.Statement
import TruthMines.Results.StarTokenGraphDomination.WalshZeroSumDomination

set_option autoImplicit false

namespace TruthMines.Results.StarTokenGraphDomination

public theorem dominationNumber_tokenGraph_star_5_add_le :
    Claim.dominationNumber_tokenGraph_star_5_add_le :=
  fun n => dominationNumber_tokenGraph_star_5_add_le_aux n

public theorem dominationNumber_tokenGraph_star_5_le :
    Claim.dominationNumber_tokenGraph_star_5_le :=
  fun n => dominationNumber_tokenGraph_star_5_le_aux n

public theorem exists_star_5_token_dominating_finset_le :
    Claim.exists_star_5_token_dominating_finset_le :=
  fun n => exists_star_5_token_dominating_finset_le_aux n

public theorem eventually_dominationNumber_tokenGraph_star_5_le :
    Claim.eventually_dominationNumber_tokenGraph_star_5_le :=
  fun ε hε => eventually_dominationNumber_tokenGraph_star_5_le_aux ε hε

public theorem two_mul_dominationNumber_tokenGraph_star_5_lt_of_ge :
    Claim.two_mul_dominationNumber_tokenGraph_star_5_lt_of_ge :=
  fun hn => two_mul_dominationNumber_tokenGraph_star_5_lt_of_ge_aux hn

public theorem eventually_two_mul_dominationNumber_tokenGraph_star_5_lt :
    Claim.eventually_two_mul_dominationNumber_tokenGraph_star_5_lt :=
  eventually_two_mul_dominationNumber_tokenGraph_star_5_lt_aux

public theorem eventually_exists_star_5_token_dominating_finset_lt_half :
    Claim.eventually_exists_star_5_token_dominating_finset_lt_half :=
  eventually_exists_star_5_token_dominating_finset_lt_half_aux

end TruthMines.Results.StarTokenGraphDomination

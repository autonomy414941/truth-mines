module

public import TruthMines.Results.ThreeGroupDeterminants.Statement
import TruthMines.Results.ThreeGroupDeterminants.HigherRankThreeGroupBounds

set_option autoImplicit false

namespace TruthMines.Results.ThreeGroupDeterminants

public theorem higher_rank_full_tail_prime_3 : Claim.higher_rank_full_tail_prime_3 :=
  fun hn k => TruthMines.ThreeGroupDeterminants.higher_rank_full_tail_prime_3 hn k

public theorem elemAbelian3Exponent_lt_mossinghoffPinner :
    Claim.elemAbelian3Exponent_lt_mossinghoffPinner :=
  fun hn => TruthMines.ThreeGroupDeterminants.elemAbelian3Exponent_lt_mossinghoffPinner hn

public theorem zmod9_prod_elemAbelian3_full_tail : Claim.zmod9_prod_elemAbelian3_full_tail :=
  fun hn k => TruthMines.ThreeGroupDeterminants.zmod9_prod_elemAbelian3_full_tail hn k

public theorem zmod9ElemAbelian3Exponent_lt_mossinghoffPinner :
    Claim.zmod9ElemAbelian3Exponent_lt_mossinghoffPinner :=
  fun hn => TruthMines.ThreeGroupDeterminants.zmod9ElemAbelian3Exponent_lt_mossinghoffPinner hn

public theorem zmod9_sq_full_tail : Claim.zmod9_sq_full_tail :=
  TruthMines.ThreeGroupDeterminants.zmod9_sq_full_tail

public theorem zmod9_sq_prod_elemAbelian3_full_tail : Claim.zmod9_sq_prod_elemAbelian3_full_tail :=
  TruthMines.ThreeGroupDeterminants.zmod9_sq_prod_elemAbelian3_full_tail

public theorem zmod9SqElemAbelian3Exponent_lt_mossinghoffPinner :
    Claim.zmod9SqElemAbelian3Exponent_lt_mossinghoffPinner :=
  TruthMines.ThreeGroupDeterminants.zmod9SqElemAbelian3Exponent_lt_mossinghoffPinner

end TruthMines.Results.ThreeGroupDeterminants

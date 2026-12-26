module

public import TruthMines.Results.MixedAbelianGroupDeterminants.Statement
import TruthMines.Results.MixedAbelianGroupDeterminants.MixedAbelianFullTailBounds

set_option autoImplicit false

namespace TruthMines.Results.MixedAbelianGroupDeterminants

open TruthMines.MixedAbelianGroupDeterminants

public theorem zmod25ProdZ5FullTailImprovementQuestion :
    Claim.zmod25ProdZ5FullTailImprovementQuestion :=
  ⟨16, by decide, TruthMines.MixedAbelianGroupDeterminants.zmod25_prod_zmod5_full_tail_sixteen⟩

public theorem zmod27ProdZ3FullTailImprovementQuestion :
    Claim.zmod27ProdZ3FullTailImprovementQuestion :=
  ⟨17, by decide, TruthMines.MixedAbelianGroupDeterminants.zmod27_prod_zmod3_full_tail⟩

public theorem zmod_pow_prod_zmod_full_tail_three : Claim.zmod_pow_prod_zmod_full_tail_three :=
  fun ht k => TruthMines.MixedAbelianGroupDeterminants.zmod_pow_prod_zmod_full_tail_three ht k

public theorem zmod27_prod_zmod3_full_tail : Claim.zmod27_prod_zmod3_full_tail :=
  TruthMines.MixedAbelianGroupDeterminants.zmod27_prod_zmod3_full_tail

public theorem zmod25_prod_zmod5_full_tail_sixteen : Claim.zmod25_prod_zmod5_full_tail_sixteen :=
  TruthMines.MixedAbelianGroupDeterminants.zmod25_prod_zmod5_full_tail_sixteen

public theorem zmod_pow_prod_zmod_full_tail_five : Claim.zmod_pow_prod_zmod_full_tail_five :=
  fun ht k => TruthMines.MixedAbelianGroupDeterminants.zmod_pow_prod_zmod_full_tail_five ht k

public theorem zmod_pow_prod_zmod_full_tail_ge_7 : Claim.zmod_pow_prod_zmod_full_tail_ge_7 :=
  TruthMines.MixedAbelianGroupDeterminants.zmod_pow_prod_zmod_full_tail_ge_7

public theorem zmod_pow_prod_zmod_pow_full_tail_ge_7 :
    Claim.zmod_pow_prod_zmod_pow_full_tail_ge_7 :=
  TruthMines.MixedAbelianGroupDeterminants.zmod_pow_prod_zmod_pow_full_tail_ge_7

public theorem zmod_pow_prod_zmod25_full_tail_five : Claim.zmod_pow_prod_zmod25_full_tail_five :=
  TruthMines.MixedAbelianGroupDeterminants.zmod_pow_prod_zmod25_full_tail_five

public theorem zmod_pow_prod_elemAbelian_full_tail_ge_7 :
    Claim.zmod_pow_prod_elemAbelian_full_tail_ge_7 :=
  TruthMines.MixedAbelianGroupDeterminants.zmod_pow_prod_elemAbelian_full_tail_ge_7

public theorem zmod_pow_prod_elemAbelian_full_tail_five :
    Claim.zmod_pow_prod_elemAbelian_full_tail_five :=
  fun ht hn k =>
    TruthMines.MixedAbelianGroupDeterminants.zmod_pow_prod_elemAbelian_full_tail_five ht hn k

end TruthMines.Results.MixedAbelianGroupDeterminants

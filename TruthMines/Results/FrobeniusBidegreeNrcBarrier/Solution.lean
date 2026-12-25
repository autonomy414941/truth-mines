module

public import TruthMines.Results.FrobeniusBidegreeNrcBarrier.Statement
import TruthMines.Results.FrobeniusBidegreeNrcBarrier.ChowdhuryBarrier

set_option autoImplicit false

namespace TruthMines.Results.FrobeniusBidegreeNrcBarrier

universe u

public theorem frobenius_bidegree_determinant_identity :
    Claim.frobenius_bidegree_determinant_identity.{u} :=
  fun p _ _ hp2 e x y => det_frobeniusBidegree_hom p hp2 e x y

public theorem frobenius_bidegree_char_three_all_open_barrier :
    Claim.frobenius_bidegree_char_three_all_open_barrier.{u} :=
  fun h k e hq hh hk hm x y hPD C₀ =>
    no_unit_in_colSpace_char_three_all_open h k e hq hh hk hm x y hPD C₀

public theorem exists_nonzero_cauchyCoeff_of_card_ge_general :
    Claim.exists_nonzero_cauchyCoeff_of_card_ge_general.{u} :=
  fun p e _ _ hp2 x y D hD hcard =>
    exists_nonzero_cauchyCoeff_of_card_ge_general_aux p e hp2 x y D hD hcard

public theorem exists_nonzero_cauchyCoeff_of_card_ge_frobeniusTwist :
    Claim.exists_nonzero_cauchyCoeff_of_card_ge_frobeniusTwist.{u} :=
  fun p h e _ _ hp2 hq hh he x y D hD hcard =>
    exists_nonzero_cauchyCoeff_of_card_ge_frobeniusTwist_aux p h e hp2 hq hh he x y D hD hcard

public theorem cauchyCoeff_eq_zero_of_ge_q_div_p :
    Claim.cauchyCoeff_eq_zero_of_ge_q_div_p.{u} :=
  fun p h e _ _ hp2 hq hh he x y E hEcard hE =>
    cauchyCoeff_eq_zero_of_ge_q_div_p_aux p h e hp2 hq hh he x y E hEcard hE

public theorem exists_trace_product_zero_locus :
    Claim.exists_trace_product_zero_locus.{u} :=
  fun p h r e _ _ hq hp5 hh3 hr1 hrp hre =>
    exists_trace_product_zero_locus_aux p h r e hq hp5 hh3 hr1 hrp hre

public theorem trace_product_zero_locus_F125 :
    Claim.trace_product_zero_locus_F125.{u} :=
  fun hq => trace_product_zero_locus_F125_aux hq

public theorem trace_product_zero_locus_F343 :
    Claim.trace_product_zero_locus_F343.{u} :=
  fun hq => trace_product_zero_locus_F343_aux hq

public theorem no_unit_in_colSpace_general :
    Claim.no_unit_in_colSpace_general.{u} :=
  fun p b e _ _ hp2 hb hm x y hPD C₀ =>
    no_unit_in_colSpace_general_aux p b e hp2 hb hm x y hPD C₀

public theorem no_unit_in_colSpace_frobeniusTwist :
    Claim.no_unit_in_colSpace_frobeniusTwist.{u} :=
  fun p h b e _ _ hp2 hq hh hb he hm x y hPD C₀ =>
    no_unit_in_colSpace_frobeniusTwist_aux p h b e hp2 hq hh hb he hm x y hPD C₀

end TruthMines.Results.FrobeniusBidegreeNrcBarrier

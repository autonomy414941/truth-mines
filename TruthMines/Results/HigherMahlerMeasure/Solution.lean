module

public import TruthMines.Results.HigherMahlerMeasure.Statement
import TruthMines.Results.HigherMahlerMeasure.NonReciprocalLowerBound

/-!
# Solution: Lower Bounds for the 2-Higher and Even-Higher Mahler Measures
-/

set_option autoImplicit false

namespace TruthMines.Results.HigherMahlerMeasure

public theorem pi_sq_div_48_lt_cStar : Claim.pi_sq_div_48_lt_cStar :=
  pi_sq_div_48_lt_cStar_aux

public theorem cStar_add_sq_le_higherMahlerMeasure_two :
    Claim.cStar_add_sq_le_higherMahlerMeasure_two :=
  fun hd hlead hconst => cStar_add_sq_le_higherMahlerMeasure_two_aux hd hlead hconst

public theorem cStar_le_higherMahlerMeasure_two : Claim.cStar_le_higherMahlerMeasure_two :=
  fun hd hlead hconst => cStar_le_higherMahlerMeasure_two_aux hd hlead hconst

public theorem cStar_le_intHigherMahlerMeasure_two : Claim.cStar_le_intHigherMahlerMeasure_two :=
  fun hP => cStar_le_intHigherMahlerMeasure_two_aux hP

public theorem pi_sq_div_48_lt_intHigherMahlerMeasure_two :
    Claim.pi_sq_div_48_lt_intHigherMahlerMeasure_two :=
  fun hP => pi_sq_div_48_lt_intHigherMahlerMeasure_two_aux hP

public theorem cStar_pow_le_intHigherMahlerMeasure_even :
    Claim.cStar_pow_le_intHigherMahlerMeasure_even :=
  fun {_} hP {_} hh => cStar_pow_le_intHigherMahlerMeasure_even_aux hP hh

public theorem not_isMonomialPoly_X_sq_sub_X_sub_one :
    Claim.not_isMonomialPoly_X_sq_sub_X_sub_one :=
  not_isMonomialPoly_X_sq_sub_X_sub_one_aux

public theorem not_isReciprocalPoly_X_sq_sub_X_sub_one :
    Claim.not_isReciprocalPoly_X_sq_sub_X_sub_one :=
  not_isReciprocalPoly_X_sq_sub_X_sub_one_aux

public theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one :
    Claim.intHigherMahlerMeasure_two_X_sq_sub_X_sub_one :=
  intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_aux

public theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_rational :
    Claim.intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_rational :=
  intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_rational_aux

public theorem intHigherMahlerMeasure_two_X_cube_add_X_add_one_gt_rational :
    Claim.intHigherMahlerMeasure_two_X_cube_add_X_add_one_gt_rational :=
  intHigherMahlerMeasure_two_X_cube_add_X_add_one_gt_rational_aux

public theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_add_X_add_one :
    Claim.intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_add_X_add_one :=
  intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_add_X_add_one_aux

end TruthMines.Results.HigherMahlerMeasure

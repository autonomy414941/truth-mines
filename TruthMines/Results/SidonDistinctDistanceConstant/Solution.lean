module

public import TruthMines.Results.SidonDistinctDistanceConstant.Statement
import TruthMines.Results.SidonDistinctDistanceConstant.ReciprocalLowerBound

/-!
# Solutions for Upper and Lower Bounds on the Sidon Reciprocal Sum (Distinct Distance Constant)
-/

set_option autoImplicit false

namespace TruthMines.Results.SidonDistinctDistanceConstant

public theorem distinctDistanceConstant_gt_beam_bound :
    Claim.distinctDistanceConstant_gt_beam_bound :=
  distinctDistanceConstant_gt_beam_bound_proof

public theorem distinctDistanceConstant_le_certified_bound :
    Claim.distinctDistanceConstant_le_certified_bound :=
  distinctDistanceConstant_le_certified_bound_proof

public theorem distinctDistanceConstant_lt_273_div_125 :
    Claim.distinctDistanceConstant_lt_273_div_125 :=
  distinctDistanceConstant_lt_273_div_125_proof

public theorem distinctDistanceConstant_certified_enclosure :
    Claim.distinctDistanceConstant_certified_enclosure :=
  ⟨distinctDistanceConstant_gt_beam_bound_proof, distinctDistanceConstant_le_certified_bound_proof⟩

public theorem summable_and_sidonReciprocalSum_le :
    Claim.summable_and_sidonReciprocalSum_le :=
  fun hS => summable_and_sidonReciprocalSum_le_proof hS

public theorem distinctDistanceConstant_eq_sSup_finset :
    Claim.distinctDistanceConstant_eq_sSup_finset :=
  distinctDistanceConstant_eq_sSup_finset_proof

public theorem isPositiveSidonSet_doublingCompletion :
    Claim.isPositiveSidonSet_doublingCompletion :=
  fun hK hne => isPositiveSidonSet_doublingCompletion_proof hK hne

public theorem sidonReciprocalSum_doublingCompletion :
    Claim.sidonReciprocalSum_doublingCompletion :=
  fun hF hne => sidonReciprocalSum_doublingCompletion_proof hF hne

end TruthMines.Results.SidonDistinctDistanceConstant

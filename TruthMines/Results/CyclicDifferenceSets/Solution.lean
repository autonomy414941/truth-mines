module

public import TruthMines.Results.CyclicDifferenceSets.Statement
import TruthMines.Results.CyclicDifferenceSets.Exclusions

namespace TruthMines.Results.CyclicDifferenceSets

public theorem no_cyclic_difference_set : Claim.no_cyclic_difference_set :=
  fun hm => no_cyclic_difference_set_aux hm

public theorem no_cyclic_3991 : Claim.no_cyclic_3991 := no_cyclic_3991_aux
public theorem no_cyclic_5317 : Claim.no_cyclic_5317 := no_cyclic_5317_aux
public theorem no_cyclic_6231 : Claim.no_cyclic_6231 := no_cyclic_6231_aux
public theorem no_cyclic_6245 : Claim.no_cyclic_6245 := no_cyclic_6245_aux
public theorem no_cyclic_6559 : Claim.no_cyclic_6559 := no_cyclic_6559_aux
public theorem no_cyclic_6799 : Claim.no_cyclic_6799 := no_cyclic_6799_aux
public theorem no_cyclic_10587 : Claim.no_cyclic_10587 := no_cyclic_10587_aux
public theorem parameters_nodup : Claim.parameters_nodup := parameters_nodup_aux
public theorem parameters_length : Claim.parameters_length := parameters_length_aux
public theorem hadamard_length : Claim.hadamard_length := hadamard_length_aux
public theorem hadamard_below_length : Claim.hadamard_below_length := hadamard_below_length_aux
public theorem gap_count : Claim.gap_count := gap_count_aux
public theorem higher_gap_count : Claim.higher_gap_count := higher_gap_count_aux
public theorem parity_count : Claim.parity_count := parity_count_aux
public theorem spacing_count : Claim.spacing_count := spacing_count_aux
public theorem orbit_count_comparison : Claim.orbit_count_comparison := orbit_count_comparison_aux
public theorem admissible_parameters : Claim.admissible_parameters := admissible_parameters_aux

end TruthMines.Results.CyclicDifferenceSets

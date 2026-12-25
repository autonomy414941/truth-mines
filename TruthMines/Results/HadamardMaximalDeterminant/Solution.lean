module

public import TruthMines.Results.HadamardMaximalDeterminant.Statement
import TruthMines.Results.HadamardMaximalDeterminant.OddSummary
import TruthMines.Results.HadamardMaximalDeterminant.ExceptionalEvenOrders

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.HadamardMaximalDeterminant

public theorem ehlichAdmissibleBicirculant_123_summary :
    Claim.ehlichAdmissibleBicirculant_123_summary :=
  ehlichAdmissibleBicirculant_123_summary_aux

public theorem borderedBicirculant_143_summary :
    Claim.borderedBicirculant_143_summary :=
  borderedBicirculant_143_summary_aux

public theorem ehlichAdmissiblePairLength67_paley :
    Claim.ehlichAdmissiblePairLength67_paley :=
  ehlichAdmissiblePairLength67_paley_aux

public theorem hadamardMaxDetRecordOrder135_proved :
    Claim.hadamardMaxDetRecordOrder135_proved :=
  hadamardMaxDetRecordOrder135_proved_aux

public theorem hadamardMaxDetRecordOrder139_proved :
    Claim.hadamardMaxDetRecordOrder139_proved :=
  hadamardMaxDetRecordOrder139_proved_aux

public theorem hadamardMaxDetOrder123FourFifthsEhlich_proved :
    Claim.hadamardMaxDetOrder123FourFifthsEhlich_proved :=
  hadamardMaxDetOrder123FourFifthsEhlich_proved_aux

public theorem order123_beats_anottra : Claim.order123_beats_anottra :=
  order123_beats_anottra_aux

public theorem order131_factorization : Claim.order131_factorization :=
  order131_factorization_aux

public theorem order135_beats_interval_bound : Claim.order135_beats_interval_bound :=
  order135_beats_interval_bound_aux

public theorem order139_beats_interval_bound : Claim.order139_beats_interval_bound :=
  order139_beats_interval_bound_aux

public theorem beat_skew_hadamard_bounds : Claim.beat_skew_hadamard_bounds :=
  beat_skew_hadamard_bounds_aux

public theorem order123_certified : Claim.order123_certified :=
  order123_certified_aux

public theorem order127_certified : Claim.order127_certified :=
  order127_certified_aux

public theorem order131_certified : Claim.order131_certified :=
  order131_certified_aux

public theorem order135_certified : Claim.order135_certified :=
  order135_certified_aux

public theorem order139_certified : Claim.order139_certified :=
  order139_certified_aux

public theorem order143_certified : Claim.order143_certified :=
  order143_certified_aux

public theorem order147_certified : Claim.order147_certified :=
  order147_certified_aux

public theorem order155_certified : Claim.order155_certified :=
  order155_certified_aux

public theorem order159_certified : Claim.order159_certified :=
  order159_certified_aux

public theorem order187_certified : Claim.order187_certified :=
  order187_certified_aux

public theorem order203_certified : Claim.order203_certified :=
  order203_certified_aux

public theorem order243_certified : Claim.order243_certified :=
  order243_certified_aux

public theorem order247_certified : Claim.order247_certified :=
  order247_certified_aux

public theorem typeI_exclusions : Claim.typeI_exclusions :=
  typeI_exclusions_aux

public theorem order134_exact_determinant : Claim.order134_exact_determinant :=
  Order134.exact_determinant_aux

public theorem order134_lower_bound : Claim.order134_lower_bound :=
  Order134.lower_bound_aux

public theorem order134_ratio : Claim.order134_ratio :=
  Order134.ratio_aux

public theorem order134_comparisons : Claim.order134_comparisons :=
  Order134.comparisons_aux

public theorem order134_obstructions : Claim.order134_obstructions :=
  Order134.obstructions_aux

public theorem order142_exact_determinant : Claim.order142_exact_determinant :=
  Order142.exact_determinant_aux

public theorem order142_lower_bound : Claim.order142_lower_bound :=
  Order142.lower_bound_aux

public theorem order142_ratio : Claim.order142_ratio :=
  Order142.ratio_aux

public theorem order142_comparisons : Claim.order142_comparisons :=
  Order142.comparisons_aux

public theorem order142_obstructions : Claim.order142_obstructions :=
  Order142.obstructions_aux

public theorem order190_exact_determinant : Claim.order190_exact_determinant :=
  Order190.exact_determinant_aux

public theorem order190_lower_bound : Claim.order190_lower_bound :=
  Order190.lower_bound_aux

public theorem order190_ratio : Claim.order190_ratio :=
  Order190.ratio_aux

public theorem order190_comparisons : Claim.order190_comparisons :=
  Order190.comparisons_aux

public theorem order190_obstructions : Claim.order190_obstructions :=
  Order190.obstructions_aux

public theorem order218_exact_determinant : Claim.order218_exact_determinant :=
  Order218.exact_determinant_aux

public theorem order218_lower_bound : Claim.order218_lower_bound :=
  Order218.lower_bound_aux

public theorem order218_ratio : Claim.order218_ratio :=
  Order218.ratio_aux

public theorem order218_comparisons : Claim.order218_comparisons :=
  Order218.comparisons_aux

public theorem order218_obstructions : Claim.order218_obstructions :=
  Order218.obstructions_aux

public theorem order238_exact_determinant : Claim.order238_exact_determinant :=
  Order238.exact_determinant_aux

public theorem order238_lower_bound : Claim.order238_lower_bound :=
  Order238.lower_bound_aux

public theorem order238_ratio : Claim.order238_ratio :=
  Order238.ratio_aux

public theorem order238_comparisons : Claim.order238_comparisons :=
  Order238.comparisons_aux

public theorem order238_obstructions : Claim.order238_obstructions :=
  Order238.obstructions_aux

public theorem order254_exact_determinant : Claim.order254_exact_determinant :=
  Order254.exact_determinant_aux

public theorem order254_lower_bound : Claim.order254_lower_bound :=
  Order254.lower_bound_aux

public theorem order254_ratio : Claim.order254_ratio :=
  Order254.ratio_aux

public theorem order254_comparisons : Claim.order254_comparisons :=
  Order254.comparisons_aux

public theorem order254_obstructions : Claim.order254_obstructions :=
  Order254.obstructions_aux

public theorem order310_exact_determinant : Claim.order310_exact_determinant :=
  Order310.exact_determinant_aux

public theorem order310_lower_bound : Claim.order310_lower_bound :=
  Order310.lower_bound_aux

public theorem order310_ratio : Claim.order310_ratio :=
  Order310.ratio_aux

public theorem order310_comparisons : Claim.order310_comparisons :=
  Order310.comparisons_aux

public theorem order310_obstructions : Claim.order310_obstructions :=
  Order310.obstructions_aux

public theorem order414_exact_determinant : Claim.order414_exact_determinant :=
  Order414.exact_determinant_aux

public theorem order414_lower_bound : Claim.order414_lower_bound :=
  Order414.lower_bound_aux

public theorem order414_ratio : Claim.order414_ratio :=
  Order414.ratio_aux

public theorem order414_comparisons : Claim.order414_comparisons :=
  Order414.comparisons_aux

public theorem order414_obstructions : Claim.order414_obstructions :=
  Order414.obstructions_aux

end TruthMines.Results.HadamardMaximalDeterminant

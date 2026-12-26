module

public import TruthMines.Results.ArbitraryNormCubicKreiss.Statement
import TruthMines.Results.ArbitraryNormCubicKreiss.Main

/-!
# Proofs for the Optimal 3D Arbitrary-Norm Kreiss Constant (`C(3) = 27 / 4`)
-/

set_option autoImplicit false

namespace TruthMines.Results.ArbitraryNormCubicKreiss

public theorem arbitraryNormKreissConstant_three_proved :
    Claim.arbitraryNormKreissConstant_three_proved :=
  arbitraryNormKreissConstant_three

public theorem arbitraryNormKreissConstant_three_lt_spijker_proved :
    Claim.arbitraryNormKreissConstant_three_lt_spijker_proved :=
  arbitraryNormKreissConstant_three_lt_spijker

public theorem norm_pow_le_twentySeven_div_four_mul_banach_cubic_proved :
    Claim.norm_pow_le_twentySeven_div_four_mul_banach_cubic_proved :=
  fun hCert _ _ _ _ _ _ hcubic hK1 hA k =>
    norm_pow_le_twentySeven_div_four_mul_banach_cubic hCert hcubic hK1 hA k

public theorem powerSup_div_kreissConstant_le_twentySeven_div_four_of_finrank_le_three_proved :
    Claim.powerSup_div_kreissConstant_le_twentySeven_div_four_of_finrank_le_three_proved :=
  fun hCert _ _ _ _ hdim A hfin =>
    powerSup_div_kreissConstant_le_twentySeven_div_four_of_finrank_le_three hCert hdim A hfin

public theorem normKreissMultiplier_le_twentySeven_div_four_of_finrank_le_three_proved :
    Claim.normKreissMultiplier_le_twentySeven_div_four_of_finrank_le_three_proved :=
  fun hCert _ _ _ _ hdim =>
    normKreissMultiplier_le_twentySeven_div_four_of_finrank_le_three hCert hdim

public theorem normKreissMultiplier_eq_twentySeven_div_four_of_finrank_eq_three_proved :
    Claim.normKreissMultiplier_eq_twentySeven_div_four_of_finrank_eq_three_proved :=
  fun hCert _ _ _ _ hdim =>
    normKreissMultiplier_eq_twentySeven_div_four_of_finrank_eq_three hCert hdim

end TruthMines.Results.ArbitraryNormCubicKreiss

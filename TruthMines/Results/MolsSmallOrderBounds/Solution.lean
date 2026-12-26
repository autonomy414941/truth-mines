module

public import TruthMines.Results.MolsSmallOrderBounds.Statement
import TruthMines.Results.MolsSmallOrderBounds.WilsonOneSpikeTruncation
import TruthMines.Results.MolsSmallOrderBounds.SignedBounds
import TruthMines.Results.MolsSmallOrderBounds.PairedLabels

/-!
# Solution: Certified Small-Order MOLS Lower Bounds and RDM Row-Quotient Width Barriers
-/

set_option autoImplicit false

namespace TruthMines.Results.MolsSmallOrderBounds

public theorem rdmRowQuotientWidthBarrier : Claim.rdmRowQuotientWidthBarrier :=
  fun _ _ _ _ _ K _ _ =>
    ⟨fun ⟨D⟩ => D.mols_le_quotient_sub_two K, fun ⟨D⟩ => D.mols_le_quotient_sub_one K⟩

public theorem maxMOLS_134_ge_7 : Claim.maxMOLS_134_ge_7 := maxMOLS_134_ge_7_aux
public theorem maxMOLS_190_ge_7 : Claim.maxMOLS_190_ge_7 := maxMOLS_190_ge_7_aux
public theorem maxMOLS_204_ge_7 : Claim.maxMOLS_204_ge_7 := maxMOLS_204_ge_7_aux
public theorem maxMOLS_218_ge_7 : Claim.maxMOLS_218_ge_7 := maxMOLS_218_ge_7_aux
public theorem maxMOLS_249_ge_8 : Claim.maxMOLS_249_ge_8 := maxMOLS_249_ge_8_aux
public theorem maxMOLS_260_ge_7 : Claim.maxMOLS_260_ge_7 := maxMOLS_260_ge_7_aux
public theorem maxMOLS_330_ge_7 : Claim.maxMOLS_330_ge_7 := maxMOLS_330_ge_7_aux
public theorem maxMOLS_345_ge_8 : Claim.maxMOLS_345_ge_8 := maxMOLS_345_ge_8_aux
public theorem maxMOLS_478_ge_7 : Claim.maxMOLS_478_ge_7 := maxMOLS_478_ge_7_aux
public theorem maxMOLS_498_ge_7 : Claim.maxMOLS_498_ge_7 := maxMOLS_498_ge_7_aux
public theorem maxMOLS_945_ge_16 : Claim.maxMOLS_945_ge_16 := Signed.maxMOLS_945_ge_16_aux
public theorem maxMOLS_1137_ge_16 : Claim.maxMOLS_1137_ge_16 := Signed.maxMOLS_1137_ge_16_aux
public theorem maxMOLS_1265_ge_16 : Claim.maxMOLS_1265_ge_16 := Signed.maxMOLS_1265_ge_16_aux
public theorem maxMOLS_1329_ge_16 : Claim.maxMOLS_1329_ge_16 := Signed.maxMOLS_1329_ge_16_aux
public theorem maxMOLS_1713_ge_16 : Claim.maxMOLS_1713_ge_16 := Signed.maxMOLS_1713_ge_16_aux
public theorem maxMOLS_2097_ge_16 : Claim.maxMOLS_2097_ge_16 := Signed.maxMOLS_2097_ge_16_aux
public theorem maxMOLS_2673_ge_16 : Claim.maxMOLS_2673_ge_16 := Signed.maxMOLS_2673_ge_16_aux
public theorem maxMOLS_2865_ge_16 : Claim.maxMOLS_2865_ge_16 := Signed.maxMOLS_2865_ge_16_aux
public theorem maxMOLS_3185_ge_16 : Claim.maxMOLS_3185_ge_16 := Signed.maxMOLS_3185_ge_16_aux
public theorem maxMOLS_3377_ge_16 : Claim.maxMOLS_3377_ge_16 := Signed.maxMOLS_3377_ge_16_aux
public theorem maxMOLS_3633_ge_16 : Claim.maxMOLS_3633_ge_16 := Signed.maxMOLS_3633_ge_16_aux
public theorem maxMOLS_3825_ge_16 : Claim.maxMOLS_3825_ge_16 := Signed.maxMOLS_3825_ge_16_aux
public theorem maxMOLS_4209_ge_16 : Claim.maxMOLS_4209_ge_16 := Signed.maxMOLS_4209_ge_16_aux
public theorem maxMOLS_4529_ge_16 : Claim.maxMOLS_4529_ge_16 := Signed.maxMOLS_4529_ge_16_aux
public theorem maxMOLS_4977_ge_16 : Claim.maxMOLS_4977_ge_16 := Signed.maxMOLS_4977_ge_16_aux
public theorem maxMOLS_5553_ge_16 : Claim.maxMOLS_5553_ge_16 := Signed.maxMOLS_5553_ge_16_aux
public theorem maxMOLS_5745_ge_16 : Claim.maxMOLS_5745_ge_16 := Signed.maxMOLS_5745_ge_16_aux
public theorem maxMOLS_5873_ge_16 : Claim.maxMOLS_5873_ge_16 := Signed.maxMOLS_5873_ge_16_aux
public theorem maxMOLS_6897_ge_16 : Claim.maxMOLS_6897_ge_16 := Signed.maxMOLS_6897_ge_16_aux
public theorem maxMOLS_9393_ge_16 : Claim.maxMOLS_9393_ge_16 := Signed.maxMOLS_9393_ge_16_aux
public theorem maxMOLS_9585_ge_16 : Claim.maxMOLS_9585_ge_16 := Signed.maxMOLS_9585_ge_16_aux
public theorem maxMOLS_7377_ge_16 : Claim.maxMOLS_7377_ge_16 := Paired.maxMOLS_7377_ge_16_aux
public theorem maxMOLS_8337_ge_16 : Claim.maxMOLS_8337_ge_16 := Paired.maxMOLS_8337_ge_16_aux

end TruthMines.Results.MolsSmallOrderBounds

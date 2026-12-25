module

public import TruthMines.Results.TripleCoverings13Blocks.Statement
import TruthMines.Results.TripleCoverings13Blocks.Main
import TruthMines.Results.TripleCoverings13Blocks.DensityBound
import TruthMines.Results.TripleCoverings13Blocks.SupportPrices
import TruthMines.Results.TripleCoverings13Blocks.SupportLinks

set_option autoImplicit false

namespace TruthMines.Results.TripleCoverings13Blocks

public theorem fractional13BlockObstruction : Claim.fractional13BlockObstruction :=
  fractional13BlockObstruction_aux

public theorem coveringNumber3_2kMinusC_eq_14 : Claim.coveringNumber3_2kMinusC_eq_14 :=
  coveringNumber3_2kMinusC_eq_14_aux

public theorem coveringNumber3_79_41 : Claim.coveringNumber3_79_41 :=
  coveringNumber3_79_41_aux

public theorem coveringNumber3_77_40 : Claim.coveringNumber3_77_40 :=
  coveringNumber3_77_40_aux

public theorem fractional_density_le : Claim.fractional_density_le :=
  fractional_density_le_aux

public theorem coveringNumber3_eq_14_of_offset : Claim.coveringNumber3_eq_14_of_offset :=
  coveringNumber3_eq_14_of_offset_aux

public theorem supportPrices_reduction : Claim.supportPrices_reduction :=
  SupportPrices.reduction_aux

public theorem supportLinks_offset_of_exclusion : Claim.supportLinks_offset_of_exclusion :=
  SupportLinks.offset_of_exclusion_aux

end TruthMines.Results.TripleCoverings13Blocks

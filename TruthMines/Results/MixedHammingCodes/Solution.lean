module

public import TruthMines.Results.MixedHammingCodes.Statement
import TruthMines.Results.MixedHammingCodes.EightTritGrid
import TruthMines.Results.MixedHammingCodes.NineTrits
import TruthMines.Results.MixedHammingCodes.Distance9
import TruthMines.Results.MixedHammingCodes.Distance10

namespace TruthMines.Results.MixedHammingCodes

public theorem eightTritGrid_bounds : Claim.eightTritGrid_bounds :=
  BinarySections.EightTritGrid.bounds

public theorem bits3Trits8_optimal : Claim.bits3Trits8_optimal :=
  BinarySections.bits3Trits8_optimal

public theorem bits5Trits8_optimal : Claim.bits5Trits8_optimal :=
  BinarySections.bits5Trits8_optimal

public theorem bits6Trits7_optimal : Claim.bits6Trits7_optimal :=
  BinarySections.bits6Trits7_optimal

public theorem bits4Trits10_optimal : Claim.bits4Trits10_optimal :=
  BinarySections.bits4Trits10_optimal

public theorem bits5Trits9_optimal : Claim.bits5Trits9_optimal :=
  BinarySections.bits5Trits9_optimal

public theorem distance7_bounds : Claim.distance7_bounds :=
  BinarySections.distance7_bounds

public theorem distance8_trits8_bound : Claim.distance8_trits8_bound :=
  BinarySections.distance8_trits8_bound

public theorem distance8_trits7_bound : Claim.distance8_trits7_bound :=
  BinarySections.distance8_trits7_bound

public theorem bits6Trits6_optimal : Claim.bits6Trits6_optimal :=
  BinarySections.bits6Trits6_optimal

public theorem bits7Trits6_upper : Claim.bits7Trits6_upper :=
  BinarySections.bits7Trits6_upper

public theorem bits8Trits6_optimal : Claim.bits8Trits6_optimal :=
  BinarySections.bits8Trits6_optimal

public theorem bits8Trits6_distance7_upper : Claim.bits8Trits6_distance7_upper :=
  BinarySections.bits8Trits6_distance7_upper

public theorem bits10Trits3_optimal : Claim.bits10Trits3_optimal :=
  BinarySections.bits10Trits3_optimal

public theorem bits12Trits2_optimal : Claim.bits12Trits2_optimal :=
  BinarySections.bits12Trits2_optimal

public theorem bits13Trit1_optimal : Claim.bits13Trit1_optimal :=
  BinarySections.bits13Trit1_optimal

public theorem bits9Trits4_upper : Claim.bits9Trits4_upper :=
  BinarySections.bits9Trits4_upper

public theorem bits10Trits4_upper : Claim.bits10Trits4_upper :=
  BinarySections.bits10Trits4_upper

public theorem bits9Trits4_optimal : Claim.bits9Trits4_optimal :=
  BinarySections.bits9Trits4_optimal

public theorem bits10Trits4_shortening : Claim.bits10Trits4_shortening :=
  BinarySections.bits10Trits4_shortening

public theorem bits2Trits9_optimal : Claim.bits2Trits9_optimal :=
  BinarySections.bits2Trits9_optimal

public theorem bits3Trits9_upper : Claim.bits3Trits9_upper :=
  BinarySections.bits3Trits9_upper

public theorem bits2Trits10_upper : Claim.bits2Trits10_upper :=
  BinarySections.bits2Trits10_upper

public theorem trits9_shortening : Claim.trits9_shortening :=
  BinarySections.trits9_shortening

public theorem distance9_upper_of_noBalancedArray : Claim.distance9_upper_of_noBalancedArray :=
  @Distance9.upper_of_noBalancedArray

public theorem distance10_optimal_size_of_noExtension : Claim.distance10_optimal_size_of_noExtension :=
  optimal_size_of_noExtension

end TruthMines.Results.MixedHammingCodes

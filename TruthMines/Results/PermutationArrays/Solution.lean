module

public import TruthMines.Results.PermutationArrays.Statement
import TruthMines.Results.PermutationArrays.Improvements
import TruthMines.Results.PermutationArrays.InsertionRange
import TruthMines.Results.PermutationArrays.ContractionBounds
import TruthMines.Results.PermutationArrays.PrimeSuccessor
import TruthMines.Results.PermutationArrays.PrimePowerOffsets
import TruthMines.Results.PermutationArrays.ReciprocalBounds

namespace TruthMines.Results.PermutationArrays

public theorem quadratic_extension : Claim.quadratic_extension :=
  fun hq hr hsize h => quadratic_extension_aux hq hr hsize h

public theorem quadratic_translation : Claim.quadratic_translation :=
  fun hq hr hsize => quadratic_translation_aux hq hr hsize

public theorem quadratic_affine : Claim.quadratic_affine :=
  fun hq hr hsize => quadratic_affine_aux hq hr hsize

public theorem quadratic_pair : Claim.quadratic_pair :=
  fun hq hsize => quadratic_pair_aux hq hsize

public theorem distinct_lengths : Claim.distinct_lengths :=
  distinct_lengths_aux

public theorem table_improvements : Claim.table_improvements :=
  table_improvements_aux

public theorem parallel_insertion_bound : Claim.parallel_insertion_bound :=
  fun h hq hr => h.bound hq hr

public theorem parallel_insertion_iff : Claim.parallel_insertion_iff :=
  fun hq hq' => parallel_insertion_iff_aux hq hq'

public theorem parallel_insertion_sqrt_bound : Claim.parallel_insertion_sqrt_bound :=
  fun h hr => h.sqrt_bound hr

public theorem contraction_bounds : Claim.contraction_bounds :=
  Contraction.contraction_bounds

public theorem prime_successor_array : Claim.prime_successor_array :=
  fun hp large => prime_successor_array_aux hp large

public theorem prime_successor_bound : Claim.prime_successor_bound :=
  fun hp large => prime_successor_bound_aux hp large

public theorem prime_power_offset_insertion : Claim.prime_power_offset_insertion :=
  fun hq hk fit room => prime_power_offset_insertion_aux hq hk fit room

public theorem prime_power_offset_scheme : Claim.prime_power_offset_scheme :=
  fun hq hr large => prime_power_offset_scheme_aux hq hr large

public theorem prime_power_offset_bound : Claim.prime_power_offset_bound :=
  fun hq hr large => prime_power_offset_bound_aux hq hr large

public theorem reciprocal_logarithmic_bound : Claim.reciprocal_logarithmic_bound :=
  fun hp hmod k hlarge => Reciprocal.logarithmic_bound hp hmod k hlarge

public theorem reciprocal_floor_bound : Claim.reciprocal_floor_bound :=
  fun hp hmod hlarge => Reciprocal.floor_bound hp hmod hlarge

public theorem reciprocal_power_of_5_bound : Claim.reciprocal_power_of_5_bound :=
  fun n hq k hlarge => Reciprocal.power_of_5_bound n hq k hlarge

public theorem reciprocal_prime_examples : Claim.reciprocal_prime_examples :=
  Reciprocal.prime_examples

end TruthMines.Results.PermutationArrays

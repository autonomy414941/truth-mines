module

public import TruthMines.Results.JacobiCubePartialSums.Statement
import TruthMines.Results.JacobiCubePartialSums.Main

/-!
# Proofs of Real-Zero Claims for Partial Sums of Jacobi's Cube Identity
-/

namespace TruthMines.Results.JacobiCubePartialSums

public theorem eval_pos_of_even : Claim.eval_pos_of_even :=
  fun hn z => eval_pos_of_even_proof hn z

public theorem jacobiCubePartialSum_roots_of_even : Claim.jacobiCubePartialSum_roots_of_even :=
  fun hn => jacobiCubePartialSum_roots_of_even_proof hn

public theorem jacobiCubePartialSum_roots_of_odd : Claim.jacobiCubePartialSum_roots_of_odd :=
  fun hn => jacobiCubePartialSum_roots_of_odd_proof hn

public theorem zero_sq_pow_le : Claim.zero_sq_pow_le :=
  zero_sq_pow_le_proof

public theorem zero_one_sq : Claim.zero_one_sq :=
  fun hζ => zero_one_sq_proof hζ

public theorem zero_lt_zero_add_two : Claim.zero_lt_zero_add_two :=
  zero_lt_zero_add_two_proof

public theorem eventually_lt_zero : Claim.eventually_lt_zero :=
  fun hz1 => eventually_lt_zero_proof hz1

public theorem exists_positive_zeros : Claim.exists_positive_zeros :=
  exists_positive_zeros_proof

public theorem vishnyakovaJacobiCubeConjecture : Claim.vishnyakovaJacobiCubeConjecture := by
  intro n
  refine ⟨jacobiCubePartialSum_roots_of_even_proof, fun hn => ?_⟩
  obtain ⟨ζ, h0, h1, hr, -⟩ := jacobiCubePartialSum_roots_of_odd_proof hn
  exact ⟨ζ, h0, h1, hr⟩

public theorem jacobiCubePartialSumPositiveZeros : Claim.jacobiCubePartialSumPositiveZeros :=
  exists_positive_zeros_proof

end TruthMines.Results.JacobiCubePartialSums

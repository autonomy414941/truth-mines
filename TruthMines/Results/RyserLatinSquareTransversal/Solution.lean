module

public import TruthMines.Results.RyserLatinSquareTransversal.Statement
import TruthMines.Results.RyserLatinSquareTransversal.UniversalAbelianQuotient
import TruthMines.Results.RyserLatinSquareTransversal.NearAndOddWeights
import TruthMines.Results.RyserLatinSquareTransversal.SubsquareAndAutotopisms

/-!
# Proofs for Signed Weights, Universal Abelian Quotients, and Transversals of Latin Squares
-/

set_option autoImplicit false

namespace TruthMines.Results.RyserLatinSquareTransversal

public theorem attainableMargins_iff_reduced : Claim.attainableMargins_iff_reduced :=
  fun hRed u v s => attainableMargins_iff_reduced_proof hRed u v s

public theorem card_nearOneWeight_missing_symbols_reduced :
    Claim.card_nearOneWeight_missing_symbols_reduced :=
  fun hL hRed i₀ j₀ => card_nearOneWeight_missing_symbols_reduced_proof hL hRed i₀ j₀

public theorem signed_weights_complete_characterization :
    Claim.signed_weights_complete_characterization :=
  fun hL =>
    ⟨every_latin_square_has_two_weight hL,
     odd_order_latin_square_has_one_weight hL,
     every_latin_square_has_near_one_weight_proof hL,
     no_odd_weight_iff_odd_cyclic_block_pattern_proof hL⟩

public theorem every_latin_square_has_near_one_weight :
    Claim.every_latin_square_has_near_one_weight :=
  fun _ _ hL i₀ j₀ => every_latin_square_has_near_one_weight_proof hL i₀ j₀

public theorem no_odd_weight_iff_odd_cyclic_block_pattern :
    Claim.no_odd_weight_iff_odd_cyclic_block_pattern :=
  fun _ _ hL => no_odd_weight_iff_odd_cyclic_block_pattern_proof hL

public theorem transversal_of_maximal_subsquare : Claim.transversal_of_maximal_subsquare :=
  fun _ _ _ _ _ hL hSub hn hSubT => transversal_of_maximal_subsquare_proof hL hSub hn hSubT

public theorem transversal_of_odd_prime_self_autotopism :
    Claim.transversal_of_odd_prime_self_autotopism :=
  fun _ _ _ _ _ hL hp hOdd hAuto hα hβ hγ hNontriv =>
    transversal_of_odd_prime_self_autotopism_proof hL hp hOdd hAuto hα hβ hγ hNontriv

public theorem transversal_of_prime_autotopism_one_moving_cycle :
    Claim.transversal_of_prime_autotopism_one_moving_cycle :=
  fun _ _ _ _ _ _ _ hL hp hf_pos hf_lt hn hAuto hα hβ hγ hNontriv hSubT =>
    transversal_of_prime_autotopism_one_moving_cycle_proof hL hp hf_pos hf_lt hn hAuto hα hβ hγ
      hNontriv hSubT

public theorem transversal_of_prime_autotopism_two_moving_cycles :
    Claim.transversal_of_prime_autotopism_two_moving_cycles :=
  fun _ _ _ _ _ _ _ hL hp hOddF hf_lt hn hAuto hα hβ hγ hNontriv hSubT =>
    transversal_of_prime_autotopism_two_moving_cycles_proof hL hp hOddF hf_lt hn hAuto hα hβ hγ
      hNontriv hSubT

end TruthMines.Results.RyserLatinSquareTransversal

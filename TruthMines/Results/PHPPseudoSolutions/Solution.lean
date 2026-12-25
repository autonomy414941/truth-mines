module

public import TruthMines.Results.PHPPseudoSolutions.Statement
import TruthMines.Results.PHPPseudoSolutions.Main

/-!
# Solution: Algebraic Pseudo-Solutions of the Negated Pigeonhole Principle
-/

set_option autoImplicit false

namespace TruthMines.Results.PHPPseudoSolutions

public theorem not_isPseudoSolution_omegaRestrictedWithHoles_all_primes :
    Claim.not_isPseudoSolution_omegaRestrictedWithHoles_all_primes :=
  fun n p m d₀ d e S _ hd₀ hd hdm hmn hS hm he =>
    not_isPseudoSolution_omegaRestrictedWithHoles_all_primes_aux n p m d₀ d e S hd₀ hd hdm hmn hS hm he

public theorem not_isPseudoSolution_omegaRestrictedWithHoles_odd_prime :
    Claim.not_isPseudoSolution_omegaRestrictedWithHoles_odd_prime :=
  fun n p m d₀ d e S _ hp hd₀ hd hdm hmn hS hm he =>
    not_isPseudoSolution_omegaRestrictedWithHoles_odd_prime_aux n p m d₀ d e S hp hd₀ hd hdm hmn hS hm he

public theorem refute_krajicek_2024_problem_4_4_odd_prime :
    Claim.refute_krajicek_2024_problem_4_4_odd_prime :=
  fun p _ hp m d hm hd =>
    refute_krajicek_2024_problem_4_4_odd_prime_aux p hp m d hm hd

public theorem refute_krajicek_2024_question_2_equal_exponent_odd_prime :
    Claim.refute_krajicek_2024_question_2_equal_exponent_odd_prime :=
  fun p _ hp L m d₀ d e hdd hm hLm hLe hLdom =>
    refute_krajicek_2024_question_2_equal_exponent_odd_prime_aux p hp L m d₀ d e hdd hm hLm hLe hLdom

public theorem not_isPseudoSolution_ens_and_subexp_all_primes :
    Claim.not_isPseudoSolution_ens_and_subexp_all_primes :=
  fun p _ S m d₀ d e hdd hS hm hmdom hedom =>
    not_isPseudoSolution_ens_and_subexp_all_primes_aux p S m d₀ d e hdd hS hm hmdom hedom

end TruthMines.Results.PHPPseudoSolutions

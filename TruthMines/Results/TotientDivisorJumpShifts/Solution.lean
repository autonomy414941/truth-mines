module

public import TruthMines.Results.TotientDivisorJumpShifts.Statement
import TruthMines.Results.TotientDivisorJumpShifts.NonSquarefreeThresholdFor3Factors
import TruthMines.Results.TotientDivisorJumpShifts.IdealPteThresholdFor4Primes

set_option autoImplicit false

namespace TruthMines.Results.TotientDivisorJumpShifts

public theorem unconditionalNonMultipleOf4JumpPrimality :
    Claim.unconditionalNonMultipleOf4JumpPrimality :=
  fun _ _ hn hh hnot4 => simultaneousJump_iff_prime_pair_of_not_4_dvd hn hh hnot4

public theorem primeSquareSimultaneousJumpExclusion :
    Claim.primeSquareSimultaneousJumpExclusion :=
  ⟨fun _ _ _ hp hn hh =>
    ⟨not_prime_sq_left_of_simultaneousJump hp hh,
     fun hnh => not_prime_sq_right_of_simultaneousJump hn hp hh hnh⟩,
   fun _ _ _ _ _ hp hq ha hb hh hsum =>
    not_composite_prime_pow_pair_of_simultaneousJump hp hq ha hb hh hsum⟩

public theorem nonSquarefreeFactorCount3MinimalShift :
    Claim.nonSquarefreeFactorCount3MinimalShift :=
  ⟨fun _ _ hn hh h1 h2 hns hj => non_squarefree_3_factor_h_ge_852 hn hh h1 h2 hns hj,
   witness_2431_3283_jump.1, by decide⟩

public theorem shiftDivisibleBy32Of4Primes :
    Claim.shiftDivisibleBy32Of4Primes :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ hp hq hh hj => shift_divisible_by_32_of_4_primes hp hq hh hj,
   witness_817594718_817595486_jump.1⟩

public theorem idealPteThresholdFor4Primes :
    Claim.idealPteThresholdFor4Primes :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ hp hq hh hj hpte =>
    ideal_pte_4_prime_sharp_threshold hp hq hh hj hpte,
   witness_657169_662929_jump.1⟩

end TruthMines.Results.TotientDivisorJumpShifts

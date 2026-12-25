module

public import TruthMines.Results.GiugaPrimalityConjecture.Statement
import TruthMines.Results.GiugaPrimalityConjecture.ReciprocalSumAndWitnesses
import TruthMines.Results.GiugaPrimalityConjecture.AdamsAndSvininClasses

/-!
# Proofs for Giuga's Primality Conjecture and Svinin's Bernoulli Classes
-/

set_option autoImplicit false

namespace TruthMines.Results.GiugaPrimalityConjecture

public theorem svininBernoulliClass10ConjectureAndObstruction :
    Claim.svininBernoulliClass10ConjectureAndObstruction :=
  ⟨fun _ _ hq hk hnot => ⟨(adams_bernoulli_theorem hq hk hnot).2.1,
     fun e hdvd => ((adams_bernoulli_theorem hq hk hnot).2.2 e hdvd).2⟩,
   fun _ hn3 hodd => svininChi_int_iff_prime_or_giugaCounterexample hn3 hodd,
   svininPrimeClass_10_empty,
   fun _ hq hq5 hmod => svininPrimeClass_2_mul_prime_empty hq hq5 hmod,
   svininPrimeClass_empty_even_le_50⟩

public theorem giugaWeakAndCarmichaelCharacterization :
    Claim.giugaWeakAndCarmichaelCharacterization :=
  ⟨fun _ hp => prime_isGiugaSum hp,
   fun _ hn hc => isGiugaCounterexample_iff hn hc,
   fun _ hn => ⟨(isGiugaCounterexample_odd hn).1, (isGiugaCounterexample_odd hn).2,
     fun _ hp _ hq => isGiugaCounterexample_normal hn hp hq⟩⟩

public theorem giugaWeakAndCarmichaelWitnessSeparation :
    Claim.giugaWeakAndCarmichaelWitnessSeparation :=
  ⟨weakGiuga_witnesses, carmichael_witnesses⟩

end TruthMines.Results.GiugaPrimalityConjecture

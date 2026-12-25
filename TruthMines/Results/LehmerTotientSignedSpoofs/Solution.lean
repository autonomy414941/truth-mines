module

public import TruthMines.Results.LehmerTotientSignedSpoofs.Statement
import TruthMines.Results.LehmerTotientSignedSpoofs.Factor11LowerBound

/-!
# Proofs for Lehmer's Totient Problem and Signed-Prime Spoofs
-/

set_option autoImplicit false

namespace TruthMines.Results.LehmerTotientSignedSpoofs

/-- Proof of `SignedPrimeLehmerUniversalPositivityAndMod3Dichotomy`. -/
public theorem signedPrimeLehmerUniversalPositivityAndMod3Dichotomy :
    Claim.signedPrimeLehmerUniversalPositivityAndMod3Dichotomy := by
  intro F k hL hk
  exact ⟨distinctSignedPrimeLehmer_odd_and_ge_3 hL hk,
    (distinctSignedPrimeLehmer_index_ge_2 hL hk).1,
    fun h3 => distinctSignedPrimeLehmer_mod_3_dichotomy hL hk h3⟩

/-- Proof of `DistinctSignedPrimeLehmerFactor11LowerBound`. -/
public theorem distinctSignedPrimeLehmerFactor11LowerBound :
    Claim.distinctSignedPrimeLehmerFactor11LowerBound := by
  refine ⟨fun F k hL hk => ⟨distinctSignedPrimeLehmer_posPrimes_card_ge_11 hL hk,
    distinctSignedPrimeLehmer_card_ge_11 hL hk,
    distinctSignedPrimeLehmer_card_ge_12_of_neg hL hk⟩,
    fun _ hn => isLehmerNumber_primeFactors_card_ge_11 hn⟩

/-- Proof of `PairwiseCCompatibilityEulerBarrierAt11`. -/
public theorem pairwiseCCompatibilityEulerBarrierAt11 :
    Claim.pairwiseCCompatibilityEulerBarrierAt11 :=
  ⟨primeCompatibilityBarrier11Set, pairwise_c_compatible_euler_barrier_11⟩

/-- Proof of `TwinPrimeAndTwoFactorDivisorCompletionReductions`. -/
public theorem twinPrimeAndTwoFactorDivisorCompletionReductions :
    Claim.twinPrimeAndTwoFactorDivisorCompletionReductions :=
  ⟨fun _ hp hp5 => twin_prime_signed_lehmer_iff hp hp5,
   fun _ _ _ _ _ hD => two_factor_divisor_completion_iff hD⟩

end TruthMines.Results.LehmerTotientSignedSpoofs

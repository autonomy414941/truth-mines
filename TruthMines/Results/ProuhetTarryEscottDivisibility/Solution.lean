module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.Statement
import TruthMines.Results.ProuhetTarryEscottDivisibility.Divisibility
import TruthMines.Results.ProuhetTarryEscottDivisibility.Thresholds

/-!
# Solutions for Sharp Prime-Power Thresholds for the Ideal Prouhet–Tarry–Escott Constant
-/

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility

public theorem moments_primorial_factorial : Claim.moments_primorial_factorial :=
  fun hm => hm.primorial_factorial

public theorem moments_prime_power_threshold : Claim.moments_prime_power_threshold :=
  fun hm hp hk hs ht => hm.prime_power_threshold hp hk hs ht

public theorem moments_mul_8_factorial_dvd : Claim.moments_mul_8_factorial_dvd :=
  fun hm hk => hm.mul_8_factorial_dvd hk

public theorem moments_mul_9_factorial_dvd : Claim.moments_mul_9_factorial_dvd :=
  fun hm hk => hm.mul_9_factorial_dvd hk

public theorem moments_mul_12_primorial_factorial_dvd :
    Claim.moments_mul_12_primorial_factorial_dvd :=
  fun hm hk => hm.mul_12_primorial_factorial_dvd hk

public theorem size_11_divisibility : Claim.size_11_divisibility :=
  size_11_divisibility_proof

public theorem size_10_witness : Claim.size_10_witness :=
  size_10_witness_proof

public theorem size_10_pow3_dvd_iff : Claim.size_10_pow3_dvd_iff :=
  size_10_pow3_dvd_iff_proof

public theorem moments_balanced_threshold : Claim.moments_balanced_threshold :=
  fun hm hp ht => hm.balanced_threshold hp ht

public theorem moments_threshold_factorial : Claim.moments_threshold_factorial :=
  fun hm hp ht => hm.threshold_factorial hp ht

public theorem padic_balanced_threshold : Claim.padic_balanced_threshold :=
  fun he ht => Padic.balanced_threshold he ht

public theorem padic_threshold_factorial : Claim.padic_threshold_factorial :=
  fun he ht => Padic.threshold_factorial he ht

public theorem padic_threshold_counterexample : Claim.padic_threshold_counterexample :=
  fun ht => Padic.threshold_counterexample ht

public theorem padic_threshold_iff : Claim.padic_threshold_iff :=
  fun p _ t l => Padic.threshold_iff p t l

public theorem padic_all_sizes : Claim.padic_all_sizes :=
  fun {_ _ _} _ hs {_} hn hc => Padic.all_sizes hs hn hc

public theorem padic_exists_pair : Claim.padic_exists_pair :=
  fun p k _ => Padic.exists_pair p k

public theorem padic_constant_iff : Claim.padic_constant_iff :=
  fun {_ _ _} _ ht hs {_} hn => Padic.constant_iff ht hs hn

end TruthMines.Results.ProuhetTarryEscottDivisibility

module

public import TruthMines.Results.ZarembaHyperbinaryRadical.Statement
import TruthMines.Results.ZarembaHyperbinaryRadical.HyperbinaryFamilies

set_option autoImplicit false

/-!
# Proofs for Hyperbinary and Seed-Reduced Radical Bounds on Zaremba's Conjecture
-/

namespace TruthMines.Results.ZarembaHyperbinaryRadical

public theorem universalHyperbinaryRadicalZarembaBound :
    Claim.universalHyperbinaryRadicalZarembaBound :=
  ⟨fun _ hq =>
    ⟨zarembaBounded_seedReducedBound hq,
     zarembaBounded_hyperbinaryRadical hq,
     zarembaBounded_bitwiseRadical hq,
     seedReducedBound_le_max_hyperbinaryRadical hq,
     two_le_hyperbinaryRadical hq,
     hyperbinaryRadical_le_bitwiseRadical hq,
     bitwiseRadical_le_radical _⟩,
   fun ps e hp he hdisj hne => bitwiseRadical_prod_prime_pow_le_sup ps e hp he hdisj hne,
   strict_four_level_hierarchy_240100⟩

public theorem hyperbinaryCarrySmoothZarembaThresholds :
    Claim.hyperbinaryCarrySmoothZarembaThresholds :=
  ⟨fun _ _ hab => hyperbinaryRadical_two_pow_mul_three_pow_le_four_iff hab,
   hyperbinaryAvoids_two_pow_iff,
   fun _ _ hab hav => zarembaBounded_two_pow_mul_three_pow_three hab hav,
   fun a k hmod =>
     ⟨zarembaBounded_two_pow_mul_three_dyadic_three a k hmod,
      zarembaBounded_two_pow_mul_five_dyadic_four a k hmod⟩,
   fun _ _ _ hnz hs => zarembaBounded_five_smooth_five hnz hs,
   fun N => ⟨zarembaBounded_five_dyadic_pow_three N, zarembaBounded_seven_dyadic_pow_four N⟩⟩

public theorem topSeedResidueDyadicPowerReductions :
    Claim.topSeedResidueDyadicPowerReductions :=
  ⟨fun _ hm5 hne6 => exists_foldableCF_topSeedCost hm5 hne6,
   fun _ N hm5 hodd => zarembaBounded_odd_dyadic_pow hm5 hodd N,
   fun _ N hk2 => zarembaBounded_four_mul_dyadic_pow hk2 N,
   fun _ N hj1 =>
     ⟨zarembaBounded_eight_mod_six_dyadic_pow hj1 N,
      zarembaBounded_eight_mod_two_dyadic_pow hj1 N⟩⟩

end TruthMines.Results.ZarembaHyperbinaryRadical

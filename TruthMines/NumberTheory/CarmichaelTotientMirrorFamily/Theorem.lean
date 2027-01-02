module

public import TruthMines.NumberTheory.CarmichaelTotientMirrorFamily.Statement
import TruthMines.NumberTheory.CarmichaelTotientMirrorFamily.Proof.MirrorFamilyMasterFormula
import TruthMines.NumberTheory.CarmichaelTotientMirrorFamily.Proof.DichotomyCollapseAndSierpinskiResolution

/-!
# Proofs for Carmichael's Totient Conjecture on the Mirror Family `X_{2^s q}`
-/

set_option autoImplicit false

namespace TruthMines.NumberTheory.CarmichaelTotientMirrorFamily

public theorem carmichaelMirrorFamilyMasterFormula :
    Claim.carmichaelMirrorFamilyMasterFormula :=
  ⟨fun _ _ => odd_totient_eq_two_pow_iff,
   oddTotient_two_pow_32_empty,
   fun _ _ hq hq_odd hs => mirror_family_master_card_eq hq hq_odd hs⟩

public theorem carmichaelMirrorDichotomyCollapseResolution :
    Claim.carmichaelMirrorDichotomyCollapseResolution :=
  ⟨fun _ _ _ hq hq_odd hs hss' hne =>
    mirror_family_next_step_card_ge_3 hq hq_odd hs hss' hne,
   fun _ hq hq_odd => mirror_family_zero_or_two_iff_always_empty hq hq_odd,
   fun _ hq hmod => mirror_family_empty_of_sierpinski_modEq hq hmod,
   infinite_primes_mirror_family_zero_or_two⟩

public theorem carmichaelMirrorEulerHorizonNonMonotonicity :
    Claim.carmichaelMirrorEulerHorizonNonMonotonicity :=
  ⟨fun _ _ _ hq hq_odd ha hℓ hd =>
    mirror_family_linear_growth_below_fermat_horizon hq hq_odd ha hℓ hd,
   fun _ _ _ hq hq_odd ha hℓ hs =>
    mirror_family_permanent_floor_above_fermat_horizon hq hq_odd ha hℓ hs,
   q31_mirror_exact_trajectory.1,
   q31_mirror_exact_trajectory.2.1,
   q31_mirror_exact_trajectory.2.2.1,
   q31_mirror_exact_trajectory.2.2.2,
   mirror_family_euler_horizon_non_monotone⟩

end TruthMines.NumberTheory.CarmichaelTotientMirrorFamily

module

public import TruthMines.Results.LehmerMahlerCongruenceBounds.Statement
import TruthMines.Results.LehmerMahlerCongruenceBounds.MahlerMeasureAndResultantDivisibility
import TruthMines.Results.LehmerMahlerCongruenceBounds.WeightedCyclotomicCofactors
import TruthMines.Results.LehmerMahlerCongruenceBounds.SingleClass2AndEvenModuli
import TruthMines.Results.LehmerMahlerCongruenceBounds.TorusPhaseFactorizationAndPairedSuprema
import TruthMines.Results.LehmerMahlerCongruenceBounds.MissingModulus6AndOddPairedBounds
import TruthMines.Results.LehmerMahlerCongruenceBounds.AlternatingResidueClassesAndBarriers

/-!
# Solutions for Lehmer's Mahler Measure Problem under Coefficient Congruences
-/

set_option autoImplicit false

namespace TruthMines.Results.LehmerMahlerCongruenceBounds

public theorem jhaThangaduraiCase5_4_2SharpeningTheorem :
    Claim.jhaThangaduraiCase5_4_2SharpeningTheorem :=
  ⟨fun _ hP hev ↦ alternating_mod_5_4_2_bounds hP hev,
   fun _ _ _ _ _ _ _ hk hu_z hu_o hu_t hv_z hv_o hv_t ↦
     unmultiplied_quadratic_lift_mod_5_barrier hk hu_z hu_o hu_t hv_z hv_o hv_t⟩

public theorem constructiveAlternatingTwoClassInfiniteFamiliesTheorem :
    Claim.constructiveAlternatingTwoClassInfiniteFamiliesTheorem :=
  fun _ hm _ hev ↦
    ⟨fun hP ↦ alternating_class_neg1_2_weighted_pow_bound hm hP hev,
     fun hP ↦ alternating_class_1_2_weighted_pow_bound hm hP hev,
     fun hP ↦ alternating_class_0_2_weighted_pow_bound hm hP hev,
     fun hP ↦ alternating_class_neg1_1_weighted_pow_bound hm hP hev⟩

public theorem oddPairedMod7And9MahlerBoundsTheorem :
    Claim.oddPairedMod7And9MahlerBoundsTheorem :=
  ⟨fun _ hP ↦ (single_class_3_mod_7_mahler_bound hP).2,
   fun _ hP ↦ (single_class_6_mod_7_mahler_bound hP).2,
   fun _ hP ↦ (single_class_8_mod_9_mahler_bound hP).2,
   fun _ _ _ _ _ _ hm_l hm_h hcop hu hul hv hvl ↦
     single_linear_lift_torus_barrier_le_6 hm_l hm_h hcop hu hul hv hvl⟩

public theorem singleClass2WeightedAndEvenModulusSharpeningTheorem :
    Claim.singleClass2WeightedAndEvenModulusSharpeningTheorem :=
  ⟨fun _ hP ↦ hP.one_lt_intMahlerMeasure,
   fun _ _ hm hP ↦ (single_class_2_weighted_mahler_bound hm hP).2,
   fun _ _ hq hP ↦ (single_class_2_even_modulus_mahler_bound hq hP).2⟩

end TruthMines.Results.LehmerMahlerCongruenceBounds

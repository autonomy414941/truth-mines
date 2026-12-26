module

public import TruthMines.Results.LehmerMahlerThueAndBiluFreeBounds.Statement
import TruthMines.Results.LehmerMahlerThueAndBiluFreeBounds.ThueSingleClassGrowth
import TruthMines.Results.LehmerMahlerThueAndBiluFreeBounds.OddBoundaryDoubledLifts
import TruthMines.Results.LehmerMahlerThueAndBiluFreeBounds.CompleteBiluFreeSingleClass
import TruthMines.Results.LehmerMahlerThueAndBiluFreeBounds.PigeonholeTwoClassPowerBounds

/-!
# Solutions for Thue-Pigeonhole and Bilu-Free Mahler Measure Bounds
-/

set_option autoImplicit false

namespace TruthMines.Results.LehmerMahlerThueAndBiluFreeBounds

public theorem thueSingleClassUnboundedDeltaGrowthTheorem :
    Claim.thueSingleClassUnboundedDeltaGrowthTheorem :=
  ⟨fun _ _ _ hm hδ hP ↦ thue_single_class_high_delta_mahler_bound hm hδ hP,
   fun _ _ _ hm hδ3 hP ↦ (thue_single_class_unbounded_delta_growth hm hδ3 hP).2⟩

public theorem oddBoundaryDoubledPowerLawTheorem :
    Claim.oddBoundaryDoubledPowerLawTheorem :=
  fun _ _ hδ hP ↦ hP.elim (odd_boundary_pos_doubled_mahler_bound hδ)
    (odd_boundary_neg_doubled_mahler_bound hδ)

public theorem completeBiluFreeSingleClassAndMod3RecordTheorem :
    Claim.completeBiluFreeSingleClassAndMod3RecordTheorem :=
  ⟨fun _ hP ↦ single_class_2_mod_3_nonreciprocal_mahler_bound hP,
   fun _ r hm ↦ biluFreeSingleClassConstant_gt_one_and_le_mahlerMeasure hm r,
   fun _ _ hδ2 h2δ ↦ jhaThangaduraiCorollary11_lt_biluFreeSingleClassConstant hδ2 h2δ⟩

public theorem threeDimensionalPigeonholeTwoClassPowerLawTheorem :
    Claim.threeDimensionalPigeonholeTwoClassPowerLawTheorem :=
  ⟨fun _ _ _ hm hδ ↦ pigeonhole_two_class_general_mahler_bound hm hδ,
   fun _ _ _ _ hm hδ hP ↦ pigeonhole_two_class_unbounded_power_law hm hδ hP⟩

end TruthMines.Results.LehmerMahlerThueAndBiluFreeBounds

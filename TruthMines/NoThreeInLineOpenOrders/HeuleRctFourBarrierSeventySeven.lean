import TruthMines.NoThreeInLineOpenOrders.HeuleRctFourBarrierEngine
import TruthMines.NoThreeInLineOpenOrders.HeuleRctFourLratSeventySevenC

set_option autoImplicit false

/-!
# Heule Concentric `n = 73` Four-Deletion `rct4` Barrier at `n = 77`
-/

namespace TruthMines.NoThreeInLineOpenOrders

/-- Concentric `146`-point `n = 73` optimal `rct4` seed embedded in `Fin 77 × Fin 77`. -/
def heuleSeedSeventyThreeInSeventySeven : Finset (GridPoint 77) :=
  seedFinsetOfOrbs 38 heuleSeedOrbsSeventySeven

/-- Pure-kernel LRAT barrier at `n = 77`: no `154`-point canonical `rct4` no-three-in-line set
retains at least `33` of the `37` shifted `n = 73` seed orbits (`≤ 4` orbit deletions). -/
theorem heule_rctFour_orbit_barrier_seventy_seven :
    ¬∃ S : Finset (GridPoint 77),
      IsNoThreeInLineSet S ∧
      S.card = 154 ∧
      IsCanonicalRctFour 77 S ∧
      33 ≤ (heuleSeedOrbsSeventySeven.filter (inSetCoord 77 S)).length := by
  have hraw := heule_rctFour_orbit_barrier_of_three_batch_lrat_split
    (m := 38) (maxDel := 4) (by omega) (by omega)
    heuleSeedOrbsSeventySeven survOtherOrbsSeventySeven
    (decodePrunedNumsTree packedPrunedSeventySevenA)
    (decodePrunedNumsTree packedPrunedSeventySevenB)
    (decodePrunedNumsTree packedPrunedSeventySevenC)
    (decodePrunedNumsTree packedPrunedSeventySevenD)
    (decodeTaggedNumsTree packedTaggedSeventySeven)
    (decodeLratNumsTree packedStepsSeventySevenA)
    (decodeLratNumsTree packedStepsSeventySevenB)
    (decodeLratNumsTree packedStepsSeventySevenC)
    prunedSeventySevenA_ok prunedSeventySevenB_ok
    prunedSeventySevenC_ok prunedSeventySevenD_ok
    taggedSetupSeventySeven_ok
    lrat_seventy_seven_batchA_ok
    lrat_seventy_seven_batchB_ok
    lrat_seventy_seven_batchC_ok
  rintro ⟨S, hS, hcard, hrct, hret⟩
  have hlen : heuleSeedOrbsSeventySeven.length = 37 := rfl
  have hret' : heuleSeedOrbsSeventySeven.length ≤
      (heuleSeedOrbsSeventySeven.filter (inSetCoord (2 * 38 + 1) S)).length + 4 := by
    rw [hlen]
    change 37 ≤ (heuleSeedOrbsSeventySeven.filter (inSetCoord 77 S)).length + 4
    omega
  exact hraw ⟨S, hS, hcard, hrct, hret'⟩

/-- Point-overlap / Hamming-ball barrier at `n = 77`: every `154`-point canonical `rct4`
no-three-in-line set on `Fin 77 × Fin 77` overlaps `heuleSeedSeventyThreeInSeventySeven` (`146`
points) in at most `128` points (at least `18` seed points must be deleted). -/
theorem heule_rctFour_point_overlap_barrier_seventy_seven
    (S : Finset (GridPoint 77))
    (hS : IsNoThreeInLineSet S) (hcard : S.card = 154) (hrct : IsCanonicalRctFour 77 S) :
    (S ∩ heuleSeedSeventyThreeInSeventySeven).card ≤ 128 := by
  by_contra hgt
  have hvalid : heuleSeedOrbsSeventySeven.all (isValidRep 38) = true := by rfl
  have hle := card_inter_seedFinset_le_four_mul_retained (m := 38) hrct hvalid
  change (S ∩ heuleSeedSeventyThreeInSeventySeven).card ≤
    4 * (heuleSeedOrbsSeventySeven.filter (inSetCoord 77 S)).length at hle
  have hret : 33 ≤ (heuleSeedOrbsSeventySeven.filter (inSetCoord 77 S)).length := by omega
  exact heule_rctFour_orbit_barrier_seventy_seven ⟨S, hS, hcard, hrct, hret⟩

end TruthMines.NoThreeInLineOpenOrders

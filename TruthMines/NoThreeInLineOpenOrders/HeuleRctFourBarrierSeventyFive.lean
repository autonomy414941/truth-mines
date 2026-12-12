import TruthMines.NoThreeInLineOpenOrders.HeuleRctFourBarrierEngine
import TruthMines.NoThreeInLineOpenOrders.HeuleRctFourLratSeventyFive

set_option autoImplicit false

/-!
# Heule Concentric `n = 73` Four-Deletion `rct4` Barrier at `n = 75`
-/

namespace TruthMines.NoThreeInLineOpenOrders

/-- Concentric `146`-point `n = 73` optimal `rct4` seed embedded in `Fin 75 × Fin 75`. -/
def heuleSeedSeventyThreeInSeventyFive : Finset (GridPoint 75) :=
  seedFinsetOfOrbs 37 heuleSeedOrbsSeventyFive

/-- Pure-kernel LRAT barrier at `n = 75`: no `150`-point canonical `rct4` no-three-in-line set
retains at least `33` of the `37` shifted `n = 73` seed orbits (`≤ 4` orbit deletions). -/
theorem heule_rctFour_orbit_barrier_seventy_five :
    ¬∃ S : Finset (GridPoint 75),
      IsNoThreeInLineSet S ∧
      S.card = 150 ∧
      IsCanonicalRctFour 75 S ∧
      33 ≤ (heuleSeedOrbsSeventyFive.filter (inSetCoord 75 S)).length := by
  have hraw := heule_rctFour_orbit_barrier_of_single_lrat_split
    (m := 37) (maxDel := 4) (by omega) (by omega)
    heuleSeedOrbsSeventyFive survOtherOrbsSeventyFive
    (decodePrunedNumsTree packedPrunedSeventyFiveA)
    (decodePrunedNumsTree packedPrunedSeventyFiveB)
    (decodePrunedNumsTree packedPrunedSeventyFiveC)
    (decodePrunedNumsTree packedPrunedSeventyFiveD)
    (decodeTaggedNumsTree packedTaggedSeventyFive)
    (decodeLratNumsTree packedStepsSeventyFive)
    prunedSeventyFiveA_ok prunedSeventyFiveB_ok
    prunedSeventyFiveC_ok prunedSeventyFiveD_ok
    taggedSetupSeventyFive_ok lrat_seventy_five_ok
  rintro ⟨S, hS, hcard, hrct, hret⟩
  have hlen : heuleSeedOrbsSeventyFive.length = 37 := rfl
  have hret' : heuleSeedOrbsSeventyFive.length ≤
      (heuleSeedOrbsSeventyFive.filter (inSetCoord (2 * 37 + 1) S)).length + 4 := by
    rw [hlen]
    change 37 ≤ (heuleSeedOrbsSeventyFive.filter (inSetCoord 75 S)).length + 4
    omega
  exact hraw ⟨S, hS, hcard, hrct, hret'⟩

/-- Point-overlap / Hamming-ball barrier at `n = 75`: every `150`-point canonical `rct4`
no-three-in-line set on `Fin 75 × Fin 75` overlaps `heuleSeedSeventyThreeInSeventyFive` (`146`
points) in at most `128` points (at least `18` seed points must be deleted). -/
theorem heule_rctFour_point_overlap_barrier_seventy_five
    (S : Finset (GridPoint 75))
    (hS : IsNoThreeInLineSet S) (hcard : S.card = 150) (hrct : IsCanonicalRctFour 75 S) :
    (S ∩ heuleSeedSeventyThreeInSeventyFive).card ≤ 128 := by
  by_contra hgt
  have hvalid : heuleSeedOrbsSeventyFive.all (isValidRep 37) = true := by rfl
  have hle := card_inter_seedFinset_le_four_mul_retained (m := 37) hrct hvalid
  change (S ∩ heuleSeedSeventyThreeInSeventyFive).card ≤
    4 * (heuleSeedOrbsSeventyFive.filter (inSetCoord 75 S)).length at hle
  have hret : 33 ≤ (heuleSeedOrbsSeventyFive.filter (inSetCoord 75 S)).length := by omega
  exact heule_rctFour_orbit_barrier_seventy_five ⟨S, hS, hcard, hrct, hret⟩

end TruthMines.NoThreeInLineOpenOrders

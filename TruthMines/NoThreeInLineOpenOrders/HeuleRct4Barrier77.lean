import TruthMines.NoThreeInLineOpenOrders.HeuleRct4BarrierEngine
import TruthMines.NoThreeInLineOpenOrders.HeuleRct4Lrat77Part3

set_option autoImplicit false

/-!
# Heule Concentric `n = 73` Four-Deletion `rct4` Barrier at `n = 77`
-/

namespace TruthMines.NoThreeInLineOpenOrders

/-- Concentric `146`-point `n = 73` optimal `rct4` seed embedded in `Fin 77 × Fin 77`. -/
def heuleSeed73In77 : Finset (GridPoint 77) :=
  seedFinsetOfOrbs 38 heuleSeedOrbs77

/-- Pure-kernel LRAT barrier at `n = 77`: no `154`-point canonical `rct4` no-three-in-line set
retains at least `33` of the `37` shifted `n = 73` seed orbits (`≤ 4` orbit deletions). -/
theorem heule_rct4_orbit_barrier_77 :
    ¬∃ S : Finset (GridPoint 77),
      IsNoThreeInLineSet S ∧
      S.card = 154 ∧
      IsCanonicalRct4 77 S ∧
      33 ≤ (heuleSeedOrbs77.filter (inSetCoord 77 S)).length := by
  have hraw := heule_rct4_orbit_barrier_of_three_batch_lrat_split
    (m := 38) (maxDel := 4) (by omega) (by omega)
    heuleSeedOrbs77 survOtherOrbs77
    (decodePrunedNumsTree packedPruned77Part1)
    (decodePrunedNumsTree packedPruned77Part2)
    (decodePrunedNumsTree packedPruned77Part3)
    (decodePrunedNumsTree packedPruned77Part4)
    (decodeTaggedNumsTree packedTagged77)
    (decodeLratNumsTree packedSteps77Batch1)
    (decodeLratNumsTree packedSteps77Batch2)
    (decodeLratNumsTree packedSteps77Batch3)
    pruned77Part1_ok pruned77Part2_ok
    pruned77Part3_ok pruned77Part4_ok
    taggedSetup77_ok
    lrat_77_batch1_ok
    lrat_77_batch2_ok
    lrat_77_batch3_ok
  rintro ⟨S, hS, hcard, hrct, hret⟩
  have hlen : heuleSeedOrbs77.length = 37 := rfl
  have hret' : heuleSeedOrbs77.length ≤
      (heuleSeedOrbs77.filter (inSetCoord (2 * 38 + 1) S)).length + 4 := by
    rw [hlen]
    change 37 ≤ (heuleSeedOrbs77.filter (inSetCoord 77 S)).length + 4
    omega
  exact hraw ⟨S, hS, hcard, hrct, hret'⟩

/-- Point-overlap / Hamming-ball barrier at `n = 77`: every `154`-point canonical `rct4`
no-three-in-line set on `Fin 77 × Fin 77` overlaps `heuleSeed73In77` (`146`
points) in at most `128` points (at least `18` seed points must be deleted). -/
theorem heule_rct4_point_overlap_barrier_77
    (S : Finset (GridPoint 77))
    (hS : IsNoThreeInLineSet S) (hcard : S.card = 154) (hrct : IsCanonicalRct4 77 S) :
    (S ∩ heuleSeed73In77).card ≤ 128 := by
  by_contra hgt
  have hvalid : heuleSeedOrbs77.all (isValidRep 38) = true := by rfl
  have hle := card_inter_seedFinset_le_four_mul_retained (m := 38) hrct hvalid
  change (S ∩ heuleSeed73In77).card ≤
    4 * (heuleSeedOrbs77.filter (inSetCoord 77 S)).length at hle
  have hret : 33 ≤ (heuleSeedOrbs77.filter (inSetCoord 77 S)).length := by omega
  exact heule_rct4_orbit_barrier_77 ⟨S, hS, hcard, hrct, hret⟩

end TruthMines.NoThreeInLineOpenOrders

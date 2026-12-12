import TruthMines.NoThreeInLineOpenOrders.HeuleRct4BarrierEngine
import TruthMines.NoThreeInLineOpenOrders.HeuleRct4Lrat75

set_option autoImplicit false

/-!
# Heule Concentric `n = 73` Four-Deletion `rct4` Barrier at `n = 75`
-/

namespace TruthMines.NoThreeInLineOpenOrders

/-- Concentric `146`-point `n = 73` optimal `rct4` seed embedded in `Fin 75 × Fin 75`. -/
def heuleSeed73In75 : Finset (GridPoint 75) :=
  seedFinsetOfOrbs 37 heuleSeedOrbs75

/-- Pure-kernel LRAT barrier at `n = 75`: no `150`-point canonical `rct4` no-three-in-line set
retains at least `33` of the `37` shifted `n = 73` seed orbits (`≤ 4` orbit deletions). -/
theorem heule_rct4_orbit_barrier_75 :
    ¬∃ S : Finset (GridPoint 75),
      IsNoThreeInLineSet S ∧
      S.card = 150 ∧
      IsCanonicalRct4 75 S ∧
      33 ≤ (heuleSeedOrbs75.filter (inSetCoord 75 S)).length := by
  have hraw := heule_rct4_orbit_barrier_of_single_lrat_split
    (m := 37) (maxDel := 4) (by omega) (by omega)
    heuleSeedOrbs75 survOtherOrbs75
    (decodePrunedNumsTree packedPruned75Part1)
    (decodePrunedNumsTree packedPruned75Part2)
    (decodePrunedNumsTree packedPruned75Part3)
    (decodePrunedNumsTree packedPruned75Part4)
    (decodeTaggedNumsTree packedTagged75)
    (decodeLratNumsTree packedSteps75)
    pruned75Part1_ok pruned75Part2_ok
    pruned75Part3_ok pruned75Part4_ok
    taggedSetup75_ok lrat_75_ok
  rintro ⟨S, hS, hcard, hrct, hret⟩
  have hlen : heuleSeedOrbs75.length = 37 := rfl
  have hret' : heuleSeedOrbs75.length ≤
      (heuleSeedOrbs75.filter (inSetCoord (2 * 37 + 1) S)).length + 4 := by
    rw [hlen]
    change 37 ≤ (heuleSeedOrbs75.filter (inSetCoord 75 S)).length + 4
    omega
  exact hraw ⟨S, hS, hcard, hrct, hret'⟩

/-- Point-overlap / Hamming-ball barrier at `n = 75`: every `150`-point canonical `rct4`
no-three-in-line set on `Fin 75 × Fin 75` overlaps `heuleSeed73In75` (`146`
points) in at most `128` points (at least `18` seed points must be deleted). -/
theorem heule_rct4_point_overlap_barrier_75
    (S : Finset (GridPoint 75))
    (hS : IsNoThreeInLineSet S) (hcard : S.card = 150) (hrct : IsCanonicalRct4 75 S) :
    (S ∩ heuleSeed73In75).card ≤ 128 := by
  by_contra hgt
  have hvalid : heuleSeedOrbs75.all (isValidRep 37) = true := by rfl
  have hle := card_inter_seedFinset_le_four_mul_retained (m := 37) hrct hvalid
  change (S ∩ heuleSeed73In75).card ≤
    4 * (heuleSeedOrbs75.filter (inSetCoord 75 S)).length at hle
  have hret : 33 ≤ (heuleSeedOrbs75.filter (inSetCoord 75 S)).length := by omega
  exact heule_rct4_orbit_barrier_75 ⟨S, hS, hcard, hrct, hret⟩

end TruthMines.NoThreeInLineOpenOrders

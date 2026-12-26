module

public import Mathlib.Analysis.SpecificLimits.Basic
public import TruthMines.Results.SidonDistinctDistanceConstant.MainBounds
public import TruthMines.Results.SidonDistinctDistanceConstant.ReciprocalWitness

/-!
# A lower bound for the distinct distance constant

The infinite doubling completion of our 2,400-term positive Sidon witness gives
`2.161546498 = 2161546498 / 10^9 < DDC`, improving the previous `2.161543284` record and
Riblet and Schehr's `2.1615001` (2026).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SidonDistinctDistanceConstant

/-- Doubling completion adds exactly the reciprocal of the last term. -/
theorem sidonReciprocalSum_doublingCompletion_proof {F : Finset ℕ}
    (hF : IsPositiveSidonFinset F) (hne : F.Nonempty) :
    sidonReciprocalSum (doublingCompletion F (F.max' hne)) =
      finsetReciprocalSum F + 1 / (F.max' hne : ℝ) := by
  let m := F.max' hne
  let g (i : ℕ) := 2 ^ (i + 1) * m
  have hm : 0 < m := hF.1 _ (F.max'_mem hne)
  have he : doublingCompletion F m = (F : Set ℕ) ∪ Set.range g := by
    ext x
    apply or_congr_right
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i - 1, by unfold g; rw [Nat.sub_add_cancel hi]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i + 1, by omega, rfl⟩
  have hd : Disjoint (F : Set ℕ) (Set.range g) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨i, rfl⟩
    have hu : g i ≤ m := Finset.le_max' F _ hx
    have hl : m < g i := by
      exact lt_mul_of_one_lt_left hm (Nat.one_lt_two_pow (by omega))
    exact hu.not_gt hl
  have hinj : Function.Injective g := by
    have hmono : StrictMono g := fun _ _ h =>
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (Nat.succ_lt_succ h)) hm
    exact hmono.injective
  have ht : IsPositiveSidonSet (Set.range g) :=
    isPositiveSidonSet_subset (isPositiveSidonSet_doublingCompletion_proof hF hne).1
      (by rw [he]; exact Set.subset_union_right)
  have hterm (i : ℕ) :
      1 / (g i : ℝ) = ((1 : ℝ) / 2) ^ i * (1 / 2 * (1 / (m : ℝ))) := by
    simp [g, pow_succ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  unfold sidonReciprocalSum finsetReciprocalSum
  rw [he, Summable.tsum_union_disjoint (f := fun x : ℕ => 1 / (x : ℝ)) hd
    (summable_and_sidonReciprocalSum_le_proof hF).1 (summable_and_sidonReciprocalSum_le_proof ht).1,
    tsum_range (fun x : ℕ => 1 / (x : ℝ)) hinj, tsum_fintype]
  congr 1
  · exact Finset.sum_coe_sort F (fun x => (1 : ℝ) / (x : ℝ))
  simp_rw [hterm]
  rw [tsum_mul_right, tsum_geometric_two, ← mul_assoc (2 : ℝ)]
  norm_num [m]

private theorem floor_le_sum {xs : List ℕ}
    (h : IsPositiveSidonFinset xs.toFinset ∧ xs.Nodup) :
    (sumFloorRecipScaled xs 0 : ℝ) / (lowerScale : ℝ) ≤ finsetReciprocalSum xs.toFinset := by
  have hs := sumFloorRecipScaled_le_real xs 0 h.2
    (fun x hx => h.1.1 x (List.mem_toFinset.mpr hx))
  simpa only [Nat.cast_zero, zero_div, zero_add] using hs

/-- The witness first departs from the recorded Kleinwaks prefix at term 90. -/
theorem beamWitness_first_change :
    beamWitness.take 89 = kleinwaksInitialList.take 89 ∧
    beamWitness[89]? = some 20269 ∧ kleinwaksInitialList[89]? = some 19857 :=
  ⟨rfl, rfl, rfl⟩

/-- At the length of Kleinwaks's finite set the prefix already exceeds `2.16151525`. -/
theorem beamWitness_prefix_bound :
    IsPositiveSidonFinset (beamWitness.take 1010).toFinset ∧
    (beamWitness.take 1010).toFinset.card = 1010 ∧
    (216151525 : ℝ) / 100000000 < finsetReciprocalSum (beamWitness.take 1010).toFinset := by
  have h := isPositiveSidonFinset_subset (E := (beamWitness.take 1010).toFinset)
    beamWitness_sidon.1 (fun _ hx => List.mem_toFinset.mpr
      (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
  have hn : (beamWitness.take 1010).Nodup := beamWitness_sidon.2.take
  refine ⟨h, ?_, lt_of_lt_of_le ?_ (floor_le_sum ⟨h, hn⟩)⟩
  · rw [List.toFinset_card_of_nodup hn, List.length_take, beamWitness_length, min_eq_left (by decide)]
  · rw [beamWitness_prefix_floor]
    norm_num [lowerScale]

/-- The witness has `2,400` distinct terms. -/
theorem beamWitness_card : beamWitness.toFinset.card = 2400 :=
  (List.toFinset_card_of_nodup beamWitness_sidon.2).trans beamWitness_length

theorem beamWitness_reciprocal_sum_gt :
    (2161546491 : ℝ) / 1000000000 < finsetReciprocalSum beamWitness.toFinset := by
  refine lt_of_lt_of_le ?_ (floor_le_sum beamWitness_sidon)
  rw [beamWitness_floor]
  norm_num [lowerScale]

theorem beamWitness_nonempty : beamWitness.toFinset.Nonempty :=
  Finset.card_pos.mp (by rw [beamWitness_card]; decide)

set_option maxRecDepth 8192 in
theorem beamWitness_max : beamWitness.toFinset.max' beamWitness_nonempty = 160924645 := by
  have hu : beamWitness.all (fun x => Nat.ble x 160924645) = true := rfl
  have hl : beamWitness.contains 160924645 = true := rfl
  apply le_antisymm
  · exact Finset.max'_le _ _ _ fun x hx =>
      Nat.ble_eq.mp (List.all_eq_true.mp hu x (List.mem_toFinset.mp hx))
  · exact Finset.le_max' _ _ (List.mem_toFinset.mpr (by simpa using hl))

/-- The 2,400-term witness completed by the successive doubles of its last term `160,924,645`. -/
def beamCompletion : Set ℕ := doublingCompletion beamWitness.toFinset 160924645

theorem beamCompletion_bound :
    IsPositiveSidonSet beamCompletion ∧ beamCompletion.Infinite ∧
    (2161546498 : ℝ) / 1000000000 < sidonReciprocalSum beamCompletion := by
  rw [beamCompletion, ← beamWitness_max]
  obtain ⟨hs, hi⟩ := isPositiveSidonSet_doublingCompletion_proof beamWitness_sidon.1 beamWitness_nonempty
  refine ⟨hs, hi, ?_⟩
  rw [sidonReciprocalSum_doublingCompletion_proof beamWitness_sidon.1, beamWitness_max]
  refine lt_of_lt_of_le ?_ (add_le_add_left (floor_le_sum beamWitness_sidon) _)
  rw [beamWitness_floor]
  norm_num [lowerScale]

/-- The supremum of reciprocal sums of positive Sidon sets exceeds `2.161546498`. -/
theorem distinctDistanceConstant_gt_beam_bound_proof :
    (2161546498 : ℝ) / 1000000000 < distinctDistanceConstant := by
  apply beamCompletion_bound.2.2.trans_le
  refine le_csSup ?_ ⟨beamCompletion, beamCompletion_bound.1, rfl⟩
  refine ⟨(2183998999999 : ℝ) / 1000000000000, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  exact (summable_and_sidonReciprocalSum_le_proof hS).2

end TruthMines.Results.SidonDistinctDistanceConstant

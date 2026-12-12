import TruthMines.NoThreeInLine.FullSymmetryRadii
import TruthMines.NoThreeInLine.WitnessEngine

/-!
# Sharp reflection bounds on odd grids

The lists below are indexed by absolute distance from the central column.
The checker sees the expanded points, so neither the permutation search nor
any structural assumptions about the lists are needed for soundness.
-/

namespace TruthMines.NoThreeInLine

/-- At horizontal distance `i` take the two ordinates at distance `offsets[i]`
from the middle, counting a zero ordinate once. Omit the centre. -/
def reflectedPoints (m : ℕ) (offsets : List ℕ) : List (ℕ × ℕ) :=
  (List.range (2 * m + 1)).flatMap fun x =>
    let y := offsets[x - m + (m - x)]?.getD 0
    if y = 0 then
      if x = m then [] else [(x, m)]
    else [(x, m - y), (x, m + y)]

/-- A strict `ort2` witness attains an upper bound valid even with extra symmetries. -/
def StrictReflectionMaximum (n k : ℕ) : Prop :=
  (∃ S : Finset (Fin n × Fin n),
    S.card = k ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin n × Fin n), IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ k)

private theorem strict_of_offsets (m : ℕ) (hm : 1 ≤ m) (offsets : List ℕ)
    (hc : checkStrictDoubleOrthoCert (2 * m + 1) (4 * m) (reflectedPoints m offsets) = true) :
    StrictReflectionMaximum (2 * m + 1) (4 * m) :=
  ⟨⟨_, strictDoubleOrtho_of_cert hc⟩,
   fun _ h hsym => card_le_four_mul_of_doubleOrthoInvariant hm h hsym⟩

/-- Neither central axis is used at order 37. -/
theorem strictReflectionMaximum_thirtySeven : StrictReflectionMaximum 37 72 :=
  strict_of_offsets 18 (by decide)
    [0, 4, 17, 3, 14, 18, 7, 11, 16, 10, 6, 13, 9, 15, 8, 5, 1, 12, 2] rfl

/-- The order 39 witness has pairs on the axes at distances 1 and 6. -/
theorem strictReflectionMaximum_thirtyNine : StrictReflectionMaximum 39 76 :=
  strict_of_offsets 19 (by decide)
    [1, 18, 15, 3, 7, 14, 0, 16, 4, 12, 2, 9, 11, 8, 19, 5, 6, 13, 10, 17] rfl

/-- The order 41 witness has pairs on the axes at distances 2 and 4. -/
theorem strictReflectionMaximum_fortyOne : StrictReflectionMaximum 41 80 :=
  strict_of_offsets 20 (by decide)
    [2, 20, 9, 16, 0, 11, 17, 10, 8, 19, 18, 7, 3, 12, 13, 5, 1, 15, 4, 6, 14] rfl

private theorem full_of_checks {n k : ℕ} (pts : List (ℕ × ℕ))
    (h : (Nat.beq pts.length k && checkInBounds n pts && checkStrictlySorted pts &&
      checkTriples pts && checkHorizClosed n pts pts && checkVertClosed n pts pts &&
      pts.all (fun p => memPair p.2 p.1 pts)) = true) :
    ∃ S : Finset (Fin n × Fin n), S.card = k ∧ IsNoThreeInLine S ∧ IsFullySymmetric S := by
  simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hlen, hb⟩, hs⟩, ht⟩, hh⟩, hv⟩, hd⟩
  refine ⟨toGridFinset n pts, (card_toGridFinset_eq_length hb hs).trans hlen,
    isNoThreeInLine_of_checks hb hs ht, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro p hp
    rw [mem_toGridFinset_iff hb] at hp ⊢
    exact horizClosed_of_check hh (p.1.1, p.2.1) hp
  · intro p hp
    rw [mem_toGridFinset_iff hb] at hp ⊢
    exact vertClosed_of_check hv (p.1.1, p.2.1) hp
  · intro p hp
    rw [mem_toGridFinset_iff hb] at hp ⊢
    exact (memPair_iff _ _ _).mp (hd (p.1.1, p.2.1) hp)

/-- Full symmetry attains the two-reflection bound at order 47. -/
theorem fullySymmetricMaximum_fortySeven :
    (∃ S : Finset (Fin 47 × Fin 47), S.card = 92 ∧ IsNoThreeInLine S ∧ IsFullySymmetric S) ∧
    (∀ S : Finset (Fin 47 × Fin 47),
      IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 92) :=
  ⟨full_of_checks (reflectedPoints 23
    [7, 11, 18, 21, 19, 9, 23, 0, 14, 5, 15, 1, 20, 22, 8, 10, 17, 16, 2, 4, 12, 3, 13, 6]) rfl,
   fun _ h hsym => card_le_four_mul_of_doubleOrthoInvariant (m := 23) (by decide) h hsym⟩

end TruthMines.NoThreeInLine

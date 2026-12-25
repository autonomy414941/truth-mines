module

public import TruthMines.Results.PairCoveringBounds.Incidence

/-!
# Attainment certificates for pair covering numbers

An integer per point encodes its incident blocks by their binary digits.
An intersection test uses bitwise AND, so the kernel need not try the blocks
one by one for each pair.
-/

@[expose] public section

namespace TruthMines.Results.PairCoveringBounds

open Finset

/-- All points have the desired incidence with each other, and each
in-range column has exactly the required number of points. -/
def checkMasks (b k : ℕ) (rows : List ℕ) : Bool :=
  (rows.all fun x => x < 2 ^ b) &&
  (rows.all fun x => rows.all fun y => (x &&& y) != 0) &&
  (List.range b).all fun j => rows.countP (fun x => x.testBit j) == k

private lemma common_bit {b x y : ℕ} (hx : x < 2 ^ b) (h : x &&& y ≠ 0) :
    ∃ j : Fin b, x.testBit j.val = true ∧ y.testBit j.val = true := by
  by_contra! hmiss
  apply h
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < b
  · have := hmiss ⟨i, hi⟩
    simp only [Nat.testBit_and, Nat.zero_testBit]
    cases he : x.testBit i
    · rfl
    · simpa using this he
  · have hz := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_gt hi)))
    simp [hz]

private lemma column_size (rows : List ℕ) (j : ℕ) :
    (univ.filter fun i : Fin rows.length => (rows.get i).testBit j = true).card =
      rows.countP (fun x => x.testBit j) := by
  have hc := (List.nodup_finRange rows.length).card_eq_countP
    (P := fun i => (rows.get i).testBit j = true)
  have he := List.countP_map (p := fun x : ℕ => x.testBit j)
    (f := rows.get) (l := List.finRange rows.length)
  rw [List.map_get_finRange] at he
  rw [he]
  simpa [Function.comp_def] using hc

/-- Decode a successful check into actual blocks with the given size and coverage. -/
theorem exists_cover_of_check {b k : ℕ} (rows : List ℕ) (h : checkMasks b k rows = true) :
    ∃ B : Fin b → Finset (Fin rows.length), IsPairCover B k 1 := by
  simp only [checkMasks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    bne_iff_ne, List.mem_range, beq_iff_eq] at h
  refine ⟨fun j => univ.filter (fun i => (rows.get i).testBit j.val = true), ?_, ?_⟩
  · intro j
    rw [column_size]
    exact h.2 j j.isLt
  · intro i j _
    obtain ⟨t, hi, hj⟩ := common_bit (h.1.1 _ (rows.get_mem i))
      (h.1.2 _ (rows.get_mem i) _ (rows.get_mem j))
    exact card_pos.mpr ⟨t, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hi, hj⟩⟩

end TruthMines.Results.PairCoveringBounds

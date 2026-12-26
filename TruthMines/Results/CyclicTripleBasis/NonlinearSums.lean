module

public import TruthMines.Results.CyclicTripleBasis.Special

/-! # Simultaneous coverage for the nonlinear block -/

@[expose] public section

open Finset

namespace TruthMines.Results.CyclicTripleBasis.Encoding

variable {T : Type} {L K C R : ℕ} {w : T} (E : Encoding w L K C R)

lemma Q_bounds : E.s.N ^ (digits L K * 3) ≤ E.Q ∧ E.Q ≤ E.s.top ^ (digits L K * 3) := by
  have ha : Fintype.card (Fin (L + 1)) + Fintype.card (RowIndex L K) = digits L K * 3 := by
    simp [RowIndex, Stage, digits, Fintype.card_sum]
    omega
  have hl (l : Fin (L + 1)) : E.s.N ≤ E.radix l := by
    have := (E.prime (.inl (.inl l))).above
    unfold radix high
    omega
  have hu (l : Fin (L + 1)) : E.radix l ≤ E.s.top :=
    (Nat.sub_le _ _).trans (E.prime (.inl (.inl l))).below.le
  rw [← ha, pow_add, pow_add]
  constructor
  · apply Nat.mul_le_mul
    · simpa [M] using prod_le_prod (s := univ) (f := fun _ => E.s.N) (g := E.radix)
        (fun l _ => hl l)
    · simpa using prod_le_prod (s := univ) (f := fun _ => E.s.N) (g := E.p)
        (fun i _ => (E.prime i).above.le)
  · apply Nat.mul_le_mul
    · simpa [M] using prod_le_prod (s := univ) (f := E.radix) (g := fun _ => E.s.top)
        (fun l _ => hu l)
    · simpa using prod_le_prod (s := univ) (f := E.p) (g := fun _ => E.s.top)
        (fun i _ => (E.prime i).below.le)

lemma size_bound : Fintype.card E.U ^ 3 ≤ E.Q := by
  rw [E.card_U, ← pow_mul]
  exact E.Q_bounds.1

lemma injective_count {i j k : Tag T} (h : Function.Injective (sums E.points i j k)) :
    (E.s.N - 1) ^ (digits L K * 3) ≤ sumCount E.points i j k := by
  rw [sumCount_inj h, E.card_U, ← pow_mul]
  exact Nat.pow_le_pow_left (Nat.sub_le _ _) _

private lemma both (b c : Bool) (i : T) (h : b ≠ c) :
    (E.s.N - 1) ^ (digits L K * 3) ≤ sumCount E.points (.inl b) (.inl c) (.inr i) := by
  cases b <;> cases c <;> try contradiction
  · rw [sumCount_comm]
    exact E.two_count i
  · exact E.two_count i

theorem sum_count (i j k : Tag T) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (E.s.N - 1) ^ (digits L K * 3) ≤ sumCount E.points i j k := by
  rcases i with b | i <;> rcases j with c | j <;> rcases k with f | k
  · cases b <;> cases c <;> cases f <;> contradiction
  · exact E.both _ _ _ (fun h => hij (congrArg Sum.inl h))
  · rw [sumCount_rotate, sumCount_rotate]
    exact E.both _ _ _ (fun h => hik (congrArg Sum.inl h.symm))
  · exact E.injective_count (E.one_special_inj _ _ _ (fun h => hjk (congrArg Sum.inr h)))
  · rw [sumCount_rotate]
    exact E.both _ _ _ (fun h => hjk (congrArg Sum.inl h))
  · rw [sumCount_rotate]
    exact E.injective_count (E.one_special_inj _ _ _ (fun h => hik (congrArg Sum.inr h.symm)))
  · rw [sumCount_rotate, sumCount_rotate]
    exact E.injective_count (E.one_special_inj _ _ _ (fun h => hij (congrArg Sum.inr h)))
  · exact E.injective_count (E.ordinary_inj _ _ _ (fun h => hij (congrArg Sum.inr h))
      (fun h => hik (congrArg Sum.inr h)) (fun h => hjk (congrArg Sum.inr h)))

end TruthMines.Results.CyclicTripleBasis.Encoding

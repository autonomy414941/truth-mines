module

public import TruthMines.Results.PrescribedBases.Variables

/-! # Simultaneously filling the slot, position and regular rows -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases.Plan.Frame

variable {V S : Type} {q b k P B : ℕ} [Fintype V] [NeZero q]
    {D : Plan V S q b k} (F : D.Frame P B)

variable [Fintype S] {L R : ℕ}

lemma fill_reserved (n : ℕ) {s : ZMod q} (hs : D.good s) (e : Fin b × S)
    (x : Pos k → Fin (L+1)) (y : ℤ)
    (hx : (∑ i, Lift.slot e.2 i (x i) : ℤ) = (F.digit (reserved s none) y).val)
    (X : Batch q k) (ht : ∀ i, X (some i) none = F.posDigit s y i) (j : Pos k) :
    (F.out n s e x X (reserved s j) : ZMod (F.m (reserved s j))) =
      F.digit (reserved s j) (y + D.carry s e * n) := by
  rw [out, Int.cast_add, extra, F.at_reserved n hs, F.digit_add, D.total_reserved hs]
  cases j with
  | none =>
    rw [ite_eq_left rfl, ite_eq_left rfl, hx, Int.cast_zero, zero_add]
    simp
  | some i =>
    simp [ht, posDigit]

/-- At each cell of a full bucket, choose a slot and all inputs for the exact
congruence, independently of the choice of center for the last position. -/
theorem fill (n : ℕ) {s : ZMod q} (hs : D.good s) (j : Fin b) (y c : ℤ)
    (hW : P+B+2*R < Lift.width k (Fintype.card S) L) (hc : |c| ≤ (R : ℤ)) :
    ∃ (e : S) (x : Pos k → Fin (L+1)) (X : Batch q k),
      Within (Lift.width k (Fintype.card S) L) X ∧
      (∀ i, X (some i) none = F.posDigit s y i) ∧
      2 * |X none none - c| ≤ (P : ℤ) + B ∧
      (F.M : ℤ) ∣ F.pack (F.out n s (j,e) x X) - (y + D.carry s (j,e) * n) := by
  have hd : (F.digit (reserved s none) y).val < Lift.width k (Fintype.card S) L :=
    (F.digit _ y).val_lt.trans_le ((F.high _).trans (by omega))
  obtain ⟨e,x,hx⟩ := Lift.slot_cover hd
  obtain ⟨u,hu⟩ := F.fill_regular n hs (j,e) x (F.start s y c) (y + D.carry s (j,e) * n)
  let X := F.start s y c + scatter (signed ∘ u)
  have ht (i) : X (some i) none = F.posDigit s y i := by simp [X, start, scatter]
  refine ⟨e, x, X, F.scatter_bound hW s y c hc u, ht, ?_, F.pack_mod ?_⟩
  · change 2 * |c + signed (u none) - c| ≤ _
    rw [add_sub_cancel_left, ← Nat.cast_add]
    exact signed_bound _
  · intro a
    rcases split_rows s a with ⟨l, rfl⟩ | ⟨r, rfl⟩
    · exact F.fill_reserved n hs (j,e) x y hx X ht l
    · exact hu r

end TruthMines.Results.PrescribedBases.Plan.Frame

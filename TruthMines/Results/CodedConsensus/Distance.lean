module

public import TruthMines.Results.CodedConsensus.Model

/-!
# Hamming balls and updates

A successful collect can have up to n errors. After a decision
the bank itself may be up to 2n bits away from the winning word.
Hence decoding uses radius 3n.
-/

@[expose] public section

namespace TruthMines.Results.CodedConsensus

open Finset Function

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

abbrev Bits (X : Type) := X → Bool

def errors (u v : Bits X) : Finset X := univ.filter (fun x => u x ≠ v x)
def gap (u v : Bits X) : ℕ := (errors u v).card

omit [DecidableEq X] in
@[simp] theorem mem_errors {u v : Bits X} {x : X} :
    x ∈ errors u v ↔ u x ≠ v x := by simp [errors]

omit [DecidableEq X] in
@[simp] theorem gap_self (u : Bits X) : gap u u = 0 := by simp [gap,errors]

omit [DecidableEq X] in
theorem gap_comm (u v : Bits X) : gap u v = gap v u := by
  unfold gap
  congr 1
  ext
  simp [ne_comm]

theorem gap_triangle (u v w : Bits X) : gap u w ≤ gap u v + gap v w := by
  apply le_trans _ (card_union_le (errors u v) (errors v w))
  apply card_le_card
  intro x
  simp only [mem_union,mem_errors]
  exact fun h => or_iff_not_imp_left.mpr fun e f => h ((not_not.mp e).trans f)

theorem gap_change (u v : Bits X) (x : X) (b : Bool) :
    gap (update u x b) v ≤ gap u v + 1 := by
  apply le_trans _ (card_insert_le x (errors u v))
  apply card_le_card
  intro y h
  by_cases e : y = x
  · exact mem_insert.mpr (.inl e)
  exact mem_insert.mpr (.inr (by simpa [e] using h))

theorem gap_copy (u v : Bits X) (x : X) :
    gap (update u x (v x)) v ≤ gap u v := by
  apply card_le_card
  intro y h
  by_cases e : y = x
  · simp [e] at h
  simpa [e] using h

theorem gap_correct {u v : Bits X} {x : X} (h : u x ≠ v x) :
    gap (update u x (v x)) v < gap u v := by
  apply lt_of_le_of_lt _ (card_erase_lt_of_mem (mem_errors.mpr h))
  apply card_le_card
  intro y hy
  by_cases e : y = x
  · simp [e] at hy
  exact mem_erase.mpr ⟨e,by simpa [e] using hy⟩

structure Code (n : ℕ) (X : Type) [Fintype X] where
  word : Fin n → Bits X
  apart : ∀ a b, a ≠ b → 6 * n < gap (word a) (word b)

namespace Code

variable (C : Code n X)

noncomputable def decode (d : Fin n) (u : Bits X) : Fin n :=
  if h : ∃ v, gap u (C.word v) ≤ 3*n then h.choose else d

omit [DecidableEq X] in
theorem selected (d : Fin n) (u : Bits X) :
    C.decode d u = d ∨ gap u (C.word (C.decode d u)) ≤ 3*n := by
  unfold decode
  split
  · rename_i h; exact .inr h.choose_spec
  exact .inl rfl

theorem unique (d : Fin n) {u : Bits X} {v : Fin n}
    (h : gap u (C.word v) ≤ 3*n) : C.decode d u = v := by
  have hex : ∃ v, gap u (C.word v) ≤ 3*n := ⟨v,h⟩
  rw [decode,dite_eq_left hex]
  by_contra e
  have := C.apart _ _ e
  have H := gap_triangle (C.word hex.choose) u (C.word v)
  rw [gap_comm (C.word hex.choose) u] at H
  have := hex.choose_spec
  omega

end Code

end TruthMines.Results.CodedConsensus

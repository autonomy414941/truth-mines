module

public import TruthMines.LatticeSandglass.Recovery
public import TruthMines.LatticeSandglass.Intervals

/-!
# Unbounded separation from full sandglasses in finite lattices

In Remark 3 of their 1994 paper, Ahlswede and Simonyi mention that
they do not know a lattice where the sandglass assertion fails.
On general finite lattices the ratio is unbounded. The question
for products of chains, including Boolean lattices, is separate.
-/

@[expose] public section

noncomputable section

namespace TruthMines.LatticeSandglass

open Finset Concept
open scoped Classical

/-- For any desired factor k, take n larger than 432 k.
All full sandglasses lose by more than this factor. -/
theorem separation {k n : ℕ} (h : 432*k < n) :
    Recovers (first n) (second n) ∧
    ∀ c : Model n, k * sand c < (first n).card * (second n).card := by
  refine ⟨recovers n,fun c ↦ ?_⟩
  rw [first_card,second_card]
  refine (Nat.mul_le_mul_left k (sand_bound c)).trans_lt ?_
  have hm : 0 < copies n := one_le_copies n
  have he := Nat.mul_lt_mul_of_pos_right h (show 0 < 3^n * copies n ^ 2 by positivity)
  linarith only [he]

/-- Recovering pairs can exceed the largest full sandglass by
an arbitrarily large factor on finite lattices. -/
theorem unbounded_gap (k : ℕ) :
    ∃ (L : Type) (_ : Lattice L) (_ : Fintype L) (_ : Nonempty L) (A B : Finset L),
      A.Nonempty ∧ B.Nonempty ∧ Recovers A B ∧ ∀ c : L, k * sand c < A.card * B.card := by
  let n := 432*k+1
  have hn : 0 < n := Nat.succ_pos _
  have hm : 0 < copies n := one_le_copies n
  refine ⟨Model n,inferInstance,inferInstance,⟨⊥⟩,first n,second n,?_,?_,
    separation (Nat.lt_succ_self _)⟩
  · rw [← card_pos,first_card]
    positivity
  rw [← card_pos,second_card]
  positivity


end TruthMines.LatticeSandglass

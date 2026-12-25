-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Statement

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

theorem read_single {p : Bound} {n : ℕ} (i : Ix p n) :
    readIndex (p := p) (n := n) (fun j => j = i) = i := by
  have h : ∃! j, j = i := ⟨i, rfl, fun _ e => e⟩
  rw [readIndex, dite_eq_left h]
  exact h.exists.choose_spec

@[simp] theorem unpack_pack (X : Shape) (n : ℕ) (x : El X n) :
    unpack X n (pack X n x) = x := by
  induction X with
  | unit => cases x; rfl
  | bit => rfl
  | idx p => exact read_single x
  | pair X Y i j =>
    simp only [pack, unpack, Fin.append_left, Fin.append_right, i, j]
    rfl
  | vec p X i =>
    funext a
    simp only [pack, unpack, Equiv.symm_apply_apply, i]

theorem card_limit (X : Shape) (n : ℕ) :
    Fintype.card (El X n) ≤ 2 ^ (X.width.val n) := by
  have h : Function.Injective (pack X n) := Function.LeftInverse.injective (unpack_pack X n)
  simpa only [Tape, Ix, Fintype.card_fun, Fintype.card_prop, Fintype.card_fin] using
    Fintype.card_le_of_injective _ h

end
end TruthMines.Results.OneQuery

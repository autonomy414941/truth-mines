module

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Minor.Restrict
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic
public import TruthMines.Results.RotasBasisConjecture.Statement

/-!
# Helper Lemmas for Rota's Basis Conjecture

Building on `IsRotaDecomposition`, `IsPaving`, `ContiguousBlockDecomp`, `cycSub`, and
`HasCirculantBandDecomposition` from `Statement.lean`, this module proves cyclic-index arithmetic
and abstract matroid basis helper lemmas used across the rank-3 splice, circulant-band, and
common-flag paving gluing proofs.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.RotasBasisConjecture

/-- **Matroid Rota's Basis Property** for `M : Matroid α` at rank `n` (allowing possibly
overlapping bases across distinct rows `i ≠ i'`). -/
def MatroidRotasBasisProp {α : Type*} (M : Matroid α) (n : ℕ) : Prop :=
  ∀ B : Fin n → Fin n → α,
    (∀ i : Fin n, Function.Injective (B i) ∧ M.IsBase (Set.range (B i))) →
    ∃ π : Fin n → Equiv.Perm (Fin n),
      ∀ c : Fin n,
        Function.Injective (fun i : Fin n => B i (π i c)) ∧
        M.IsBase (Set.range (fun i : Fin n => B i (π i c)))

/-- Modular cancellation law `((j - m) + m) mod (n + 1) = j` for `cycSub`. -/
theorem cycSub_add_mod {n : ℕ} (x : Fin (n + 1)) (m : ℕ) :
    ((cycSub x m).1 + m) % (n + 1) = x.1 := by
  dsimp [cycSub]
  have hr : m % (n + 1) < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
  rw [Nat.add_mod, Nat.mod_mod]
  have hcancel : (x.1 + (n + 1) - m % (n + 1)) % (n + 1) + m % (n + 1) ≡
      (x.1 + (n + 1) - m % (n + 1)) + m % (n + 1) [MOD (n + 1)] :=
    (Nat.mod_modEq _ (n + 1)).add_right _
  rw [hcancel]
  have hsum : x.1 + (n + 1) - m % (n + 1) + m % (n + 1) = x.1 + (n + 1) := by omega
  rw [hsum, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt x.2

end TruthMines.Results.RotasBasisConjecture

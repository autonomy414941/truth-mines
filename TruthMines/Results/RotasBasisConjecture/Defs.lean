module

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Minor.Restrict
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic
public import TruthMines.Results.RotasBasisConjecture.Statement

/-!
# Core Definitions for Rota's Basis Conjecture

This module sets up the general matroid and linear-algebraic formulations of Rota's Basis
Conjecture (Rota 1989; Huang–Rota 1994) together with cyclic index arithmetic (`cycSub`) and the
circulant rectangular Rota band decomposition property (`HasCirculantBandDecomposition`) for
arbitrary abstract matroids `M : Matroid α`.

Note on generality: `MatroidRotasBasisProp` and `HasCirculantBandDecomposition` take injective
enumerations `B i : Fin n → α` of bases of `M` without requiring the sets `Set.range (B i)` to be
pairwise disjoint across distinct rows `i ≠ i'`; the classical disjoint-bases formulation of
Huang–Rota (1994) is the special case where the row ranges are pairwise disjoint.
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

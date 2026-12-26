module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import TruthMines.Results.TutteFiveFlowConjecture.Defs

/-!
# Base vertices and wire endpoints of the superposition

The base layout follows I. Allie, *Oddness to resistance ratios in cubic
graphs* (2019). Three chains of Petersen fragments run between successive
corners. A central hub is adjacent to all three corners. The edge set of
the superposed graph is defined directly in `CycSixSnarkGraph`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.Results.TutteFiveFlowUnitVectors

/-! ### Base vertices -/

/-- Vertices of the base graph (`1 + 3 * 9 + 3 * b * 8 = 28 + 24 * b` vertices). -/
inductive SnarkV (b : ℕ) : Type
  | hub : SnarkV b
  | corner (c : Fin 3) (v : Fin 9) : SnarkV b
  | block (c : Fin 3) (i : Fin b) (v : Fin 8) : SnarkV b
  deriving DecidableEq

/-- Equivalence between `SnarkV b` and `Unit ⊕ (Fin 3 × Fin 9) ⊕ (Fin 3 × Fin b × Fin 8)`. -/
def snarkVEquiv (b : ℕ) :
    (Unit ⊕ (Fin 3 × Fin 9) ⊕ (Fin 3 × Fin b × Fin 8)) ≃ SnarkV b where
  toFun
    | .inl () => .hub
    | .inr (.inl (c, v)) => .corner c v
    | .inr (.inr (c, i, v)) => .block c i v
  invFun
    | .hub => .inl ()
    | .corner c v => .inr (.inl (c, v))
    | .block c i v => .inr (.inr (c, i, v))
  left_inv
    | .inl () => rfl
    | .inr (.inl (_, _)) => rfl
    | .inr (.inr (_, _, _)) => rfl
  right_inv
    | .hub => rfl
    | .corner _ _ => rfl
    | .block _ _ _ => rfl

instance instFintypeSnarkV (b : ℕ) : Fintype (SnarkV b) :=
  Fintype.ofEquiv _ (snarkVEquiv b)

/-- Right-terminal local vertex (`5` or `6`) for wire track `t : Fin 2` in `X`. -/
def xRightTerm (t : Fin 2) : Fin 8 := if t = 0 then 5 else 6

/-- Left-terminal local vertex (`0` or `3`) for wire track `t : Fin 2` in `X`. -/
def xLeftTerm (t : Fin 2) : Fin 8 := if t = 0 then 0 else 3

/-- Right-terminal local vertex (`5` or `6`) for wire track `t : Fin 2` in `C`. -/
def cRightTerm (t : Fin 2) : Fin 9 := if t = 0 then 5 else 6

/-- Left-terminal local vertex (`0` or `3`) for wire track `t : Fin 2` in `C`. -/
def cLeftTerm (t : Fin 2) : Fin 9 := if t = 0 then 0 else 3

/-- Source vertex of wire `(c, j, t)` in the base graph. -/
def wireSrc (b : ℕ) (c : Fin 3) (j : Fin (b + 1)) (t : Fin 2) : SnarkV b :=
  if h : (j : ℕ) = 0 then
    .corner c (cRightTerm t)
  else
    .block c ⟨(j : ℕ) - 1, by omega⟩ (xRightTerm t)

/-- Destination vertex of wire `(c, j, t)` in the base graph. -/
def wireDst (b : ℕ) (c : Fin 3) (j : Fin (b + 1)) (t : Fin 2) : SnarkV b :=
  if h : (j : ℕ) < b then
    .block c ⟨(j : ℕ), h⟩ (xLeftTerm t)
  else
    .corner (c + 1) (cLeftTerm t)

lemma fin3_add_one_eq_iff : ∀ c₀ c : Fin 3, c₀ + 1 = c ↔ c₀ = c - 1 := by decide
end TruthMines.Results.TutteFiveFlowConjecture

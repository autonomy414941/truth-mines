module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Generalized modular gates and the switching parameters
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularSwitch

open Finset

abbrev Point (n : ℕ) := Finset (Fin n)

variable {n s m : ℕ}

/-- A generalized bottom gate reads one affine residue. Its table gives
its natural number contribution to the top sum. Zero and the gate's
wire multiplicity as table values give the usual Boolean bottom gate.
Allowing an arbitrary table includes constants, negations and direct wires. -/
structure Bank (n s m : ℕ) where
  weight : Fin s → Fin n → ZMod m
  shift : Fin s → ZMod m
  table : Fin s → ZMod m → ℕ

def Bank.total (C : Bank n s m) (x : Point n) : ℕ :=
  ∑ i, C.table i (C.shift i + ∑ j ∈ x, C.weight i j)

/-- The top accepting set and the target accepting set are arbitrary. -/
def Computes {u q : ℕ} (C : Bank n s m) (A : ZMod u → Bool) (R : ZMod q → Bool) : Prop :=
  ∀ x : Point n, A (C.total x : ZMod u) = R (x.card : ZMod q)

/-- The degree needed to detect equality of the two top p-parts.
The top p-part has order P and the bottom modulus is m. -/
def cost (P m : ℕ) : ℕ := (P-1)*(m-1)

/-- Repeat each bit this many times, and turn on exactly P*m copies. -/
def copies (P m : ℕ) : ℕ := P*m + cost P m

def tests (P m : ℕ) : ℕ := (copies P m).choose (P*m)


end TruthMines.ModularSwitch

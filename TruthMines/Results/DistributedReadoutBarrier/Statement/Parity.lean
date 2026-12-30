module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Sets

/-!
# Bounded-degree diagonal input

One row rejects when the parity of its four distinct bits differs from its right hand side.
There are 16n rows and 8n input qubits.
-/

@[expose] public section

namespace TruthMines.Results.DistributedReadoutBarrier

abbrev Row (n : ℕ) := Fin (16*n)
abbrev Wire (n : ℕ) := Fin (8*n)
abbrev Slot (n : ℕ) := Row n × Fin 4
abbrev Input (n : ℕ) := Wire n → Fin 2

structure Instance (n : ℕ) where
  port : Slot n → Wire n
  rhs : Row n → Fin 2

variable {n : ℕ}

def Instance.sparse (A : Instance n) : Prop :=
  (∀ r, Function.Injective (fun j => A.port (r,j))) ∧
  ∀ v, (Finset.univ.filter (fun i => A.port i = v)).card ≤ 16

def parity (p : Slot n → Wire n) (x : Input n) (r : Row n) : Fin 2 :=
  ∑ j : Fin 4, x (p (r,j))

/-- The output of a nondemolition measurement of the diagonal reject projector of row r. -/
def Instance.bit (A : Instance n) (x : Input n) (r : Row n) : Fin 2 :=
  if parity A.port x r = A.rhs r then 0 else 1

def Instance.violations (A : Instance n) (x : Input n) : ℕ :=
  (Finset.univ.filter (fun r => A.bit x r ≠ 0)).card

end TruthMines.Results.DistributedReadoutBarrier

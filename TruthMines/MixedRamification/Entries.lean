module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Integer matrix computations for integral monodromy

Evaluate a product by taking scalar products of rows against columns.
The kernel checks the resulting entries. The matrix identities are statements
about ordinary Mathlib matrices, including their usual multiplication.
-/

@[expose] public section

namespace TruthMines.MixedRamification

open Matrix
open scoped Matrix

abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ
abbrev Sq (n : ℕ) := Rect n n

namespace Entries

abbrev Table := List (List ℤ)

variable {m n k : ℕ}

/-- Rectangular slice, with zero extension outside the input. -/
def read (m n : ℕ) (l : Table) : Rect m n :=
  Matrix.of fun i j => ((l[i.val]?).getD [])[j.val]?.getD 0

def rows (A : Rect m n) : Table := List.ofFn fun i => List.ofFn (A i)

theorem ext {A B : Rect m n} (h : rows A = rows B) : A = B := by
  ext i j
  have e := congrArg (fun t : Table => ((t[i.val]?).getD [])[j.val]?.getD 0) h
  simpa [rows, List.getElem?_ofFn] using e

def dot : List ℤ → List ℤ → ℤ
  | a :: x, b :: y => a * b + dot x y
  | _, _ => 0

def product (X Y : Table) : Table :=
  X.map fun x => Y.map fun y => dot x y

theorem dot_eval (x y : Fin n → ℤ) :
    dot (List.ofFn x) (List.ofFn y) = ∑ j, x j * y j := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dot, Fin.sum_univ_succ, ih]

theorem product_eval (A : Rect m k) (B : Rect k n) :
    rows (A * B) = product (rows A) (rows Bᵀ) := by
  simp [rows, product, List.map_ofFn, Function.comp_def, dot_eval]
  rfl

def entryAdd (X Y : Table) : Table :=
  X.zipWith (List.zipWith (· + ·)) Y

private theorem zip_eval {α β γ : Type} (f : α → β → γ) (x : Fin n → α) (y : Fin n → β) :
    List.zipWith f (List.ofFn x) (List.ofFn y) = List.ofFn (fun i => f (x i) (y i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.zipWith_cons_cons]
    rw [ih]

theorem add_eval (A B : Rect m n) :
    rows (A + B) = entryAdd (rows A) (rows B) := by
  simp [rows, entryAdd, zip_eval]
  rfl

end Entries

end TruthMines.MixedRamification

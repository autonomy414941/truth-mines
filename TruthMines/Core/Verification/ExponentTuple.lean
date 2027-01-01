module

/-! # Exponent tuple payloads

A tuple with one distinguished first coordinate and `n` remaining coordinates
is represented by a right-associated product of natural numbers. The encoding
retains the literal layout used by the five- and six-variable certificates.
The homogeneous and Artinian degree tests are shared at all dimensions.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Verification.ExponentTuple

/-- A right-associated exponent tuple in `n+1` variables. -/
abbrev Tuple : Nat → Type
  | 0 => Nat
  | n + 1 => Nat × Tuple n

/-- The function view of an exponent tuple. -/
def toFun : (n : Nat) → Tuple n → Fin (n + 1) → Nat
  | 0, x, _ => x
  | n + 1, x, i => Fin.cases x.1 (toFun n x.2) i

/-- Construct a literal-layout tuple from its function view. -/
def ofFun : (n : Nat) → (Fin (n + 1) → Nat) → Tuple n
  | 0, f => f 0
  | n + 1, f => (f 0, ofFun n fun i => f i.succ)

/-- Total degree. -/
def degree : (n : Nat) → Tuple n → Nat
  | 0, x => x
  | n + 1, x => x.1 + degree n x.2

/-- Componentwise addition, corresponding to monomial multiplication. -/
def add : (n : Nat) → Tuple n → Tuple n → Tuple n
  | 0, a, b => (show Nat from a) + (show Nat from b)
  | n + 1, a, b => (a.1 + b.1, add n a.2 b.2)

/-- Every coordinate is strictly less than the pure-power generator degree. -/
def allBelow : (n d : Nat) → Tuple n → Bool
  | 0, d, x => (show Nat from x) < d
  | n + 1, d, x => x.1 < d && allBelow n d x.2

/-- Check total degree `j`. -/
def isHomogDeg (n j : Nat) (x : Tuple n) : Bool := degree n x == j

/-- Check that the tuple is an allowed degree-`j` monomial modulo all pure powers. -/
def isArtinianDeg (n d j : Nat) (x : Tuple n) : Bool :=
  allBelow n d x && isHomogDeg n j x

end TruthMines.Core.Verification.ExponentTuple

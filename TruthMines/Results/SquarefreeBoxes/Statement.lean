module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Statements for Squarefree Values in Arbitrary Rectangles

Defines the cube/rectangle counting functions, local square-modulus frequencies,
Euler product density, discrepancy terms, and the three headline claims:

* `Claim.results`
* `Claim.rectangles`
* `Claim.strong_density`
-/

@[expose] public section

open Filter MvPolynomial Finset
open scoped Classical Topology

noncomputable section

namespace SquarefreeBoxes

def cube (α : Type) [Fintype α] (N : ℕ) : Finset (α → ℕ) :=
  Fintype.piFinset (fun _ => range N)

variable {α : Type}

def output (F : MvPolynomial α ℤ) (x : α → ℕ) : ℤ :=
  eval (fun i => (x i : ℤ)) F

variable [Fintype α]

def residues (F : MvPolynomial α ℤ) (q N : ℕ) :=
  (cube α N).filter fun x => (q : ℤ) ∣ output F x

def raw (F : MvPolynomial α ℤ) (q N : ℕ) : ℝ := #(residues F q N)

def rho (F : MvPolynomial α ℤ) (q : ℕ) := raw F q q

def frequency (F : MvPolynomial α ℤ) (m : ℕ) : ℝ :=
  rho F (m^2) / ((m : ℝ)^2)^Fintype.card α

def density (F : MvPolynomial α ℤ) := ∏' p : Nat.Primes, (1 - frequency F p.val)

def hits (F : MvPolynomial α ℤ) (N m : ℕ) :=
  (cube α N).filter fun x => output F x ≠ 0 ∧ (m : ℤ)^2 ∣ output F x

def actual (F : MvPolynomial α ℤ) (N m : ℕ) : ℝ := #(hits F N m)

def discrepancy (F : MvPolynomial α ℤ) (N m : ℕ) :=
  |actual F N m - (N : ℝ)^Fintype.card α * frequency F m|

def deviation (F : MvPolynomial α ℤ) (N m : ℕ) :=
  if Squarefree m then discrepancy F N m else 0

def count (F : MvPolynomial α ℤ) (N : ℕ) :=
  #((cube α N).filter (fun x => Squarefree (output F x)))

def rect (A : α → ℕ) : Finset (α → ℕ) := Fintype.piFinset (fun i => range (A i))

def rectCount (F : MvPolynomial α ℤ) (A : α → ℕ) :=
  #((rect A).filter (fun x => Squarefree (output F x)))

end SquarefreeBoxes

namespace TruthMines.Results.SquarefreeBoxes

open _root_.SquarefreeBoxes

/-- The error in the count is bounded by the sum of absolute discrepancies.
The latter compares the count at each squarefree modulus, excluding zeros,
with the prediction from complete residue classes. -/
def Claim.results : Prop :=
  ∀ {α : Type} [Fintype α] [Nonempty α] {F : MvPolynomial α ℤ},
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ {ε : ℝ}, 0 < ε →
    Summable (fun p : Nat.Primes => frequency F p.val) ∧
    HasProd (fun p : Nat.Primes => 1 - frequency F p.val) (density F) ∧
    (0 < density F ↔ ∀ p : Nat.Primes, ∃ x : α → ℕ, ¬(p.val : ℤ)^2 ∣ output F x) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → Summable (deviation F N) ∧
      |(count F N : ℝ) - (N : ℝ)^Fintype.card α * density F| ≤ ∑' m, deviation F N m ∧
      ∑' m, deviation F N m ≤ C * (N : ℝ)^((Fintype.card α : ℝ) - 1/2 + ε)

/-- For **every** rectangle with sides at least S the relative error
is bounded in terms of S alone. The implied constant depends on F
and ε. There is no upper bound on the other side lengths. -/
def Claim.rectangles : Prop :=
  ∀ {α : Type} [Fintype α] [Nonempty α] {F : MvPolynomial α ℤ},
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℕ, 0 < S → ∀ A : α → ℕ, (∀ i, S ≤ A i) →
      |(rectCount F A : ℝ) / #(rect A) - density F| ≤ C * (S : ℝ)^(ε-1/2)

/-- Strong density, with all side lengths tending to infinity independently. -/
def Claim.strong_density : Prop :=
  ∀ {α : Type} [Fintype α] [Nonempty α] {F : MvPolynomial α ℤ},
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    Tendsto (fun A : α → ℕ => (rectCount F A : ℝ) / #(rect A)) atTop (𝓝 (density F))

end TruthMines.Results.SquarefreeBoxes

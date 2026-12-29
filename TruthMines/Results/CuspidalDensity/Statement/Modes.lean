module

public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Exponential Dirichlet series

For each prime power, factor the matrix of coefficients of the Euler
logarithms as a Gram matrix. Enumerate its coordinates by natural
numbers. A mode records how many times each coordinate occurs in the
exponential. The norm of the underlying prime power is the size of the
coordinate. Different coordinates, and different modes, may have equal
size. This convention includes ramified primes.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Complex
open scoped ComplexConjugate

abbrev Mode := ℕ →₀ ℕ

/-- The multiplicative size function on the free commutative monoid.
Only finitely many modes may have size below each fixed bound. -/
structure Scale where
  size : Mode → ℕ
  unit : size 0 = 1
  mul : ∀ a b : Mode, size (a + b) = size a * size b
  large : ∀ a : Mode, a ≠ 0 → 1 < size a
  locallyFinite : ∀ n : ℕ, {a : Mode | size a ≤ n}.Finite

/-- Total number of factors with repetition. -/
def degree (a : Mode) : ℕ := a.sum (fun _ k => k)

/-- Inverse multi-index factorial. -/
def mass (a : Mode) : ℝ := a.prod (fun _ k => (k.factorial : ℝ)⁻¹)

/-- Monomial attached to one row of the logarithmic coefficient matrix. -/
def monomial (u : ℕ → ℂ) (a : Mode) : ℂ := a.prod (fun j k => (u j) ^ k)

/-- Contribution to the kernel after exponentiation. -/
def pairTerm (q : Scale) (u v : ℕ → ℂ) (s : ℂ) (a : Mode) : ℂ :=
  mass a * (monomial u a * conj (monomial v a)) * (q.size a : ℂ) ^ (-s)

/-- Absolute diagonal sum with the logarithm multiplied by four.
With the factor 4 omitted this is the positive diagonal series itself. -/
def diagonalTerm (q : Scale) (u : ℕ → ℂ) (δ : ℝ) (a : Mode) : ℝ :=
  4 ^ degree a * mass a * ‖monomial u a‖ ^ 2 / (q.size a : ℝ) ^ (1 + δ)

end TruthMines.Results.CuspidalDensity

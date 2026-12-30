module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

/-! The two-plane discriminant polynomial.

The independent variables are the two coefficients of the exceptional
divisors. The parameter b comes from a squared length for the original
form. The geometric computation giving the polynomial is separate. -/

@[expose] public section

namespace TruthMines.Results.PlaneDiscriminants

open Finset

variable {K : Type*} [Field K]

/-- The rational function on inputs other than -1. -/
def value (n : ℕ) (t : K) : K := t ^ n / (1 + t)

/-- The normalized determinant in the two-center calculation. -/
def poly (n : ℕ) (b x y : K) : K :=
  (1 + x) * (1 + y) - b * (x ^ n * (1 + y) + y ^ n * (1 + x))

/-- Ordered pairs of distinct admissible inputs in a common fiber. -/
def Collision (n : ℕ) (x y : K) : Prop :=
  x ≠ -1 ∧ y ≠ -1 ∧ x ≠ y ∧ value n x = value n y

/-- The ratio determines a collision even over infinite fields. -/
def Claim.ratio : Prop :=
  ∀ {K : Type*} [Field K] {n : ℕ}, 0 < n → ∀ x y x' y' : K,
    Collision n x y → Collision n x' y' → x / y = x' / y' → x = x' ∧ y = y'

/-- The value set occupies at least half the field. -/
def Claim.size : Prop :=
  ∀ {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}, 0 < n →
    Fintype.card K ≤ 2 * (((univ : Finset K).erase (-1)).image (value n)).card

/-- Two admissible inputs suffice for any prescribed sum in odd cardinality. -/
def Claim.cover : Prop :=
  ∀ {K : Type*} [Field K] [Fintype K] {n : ℕ}, 0 < n → Odd (Fintype.card K) →
    ∀ a : K, ∃ x y, x ≠ -1 ∧ y ≠ -1 ∧ value n x + value n y = a

/-- The implication for all two-plane parameters is equality of the
original squared lengths. This includes zero lengths. -/
def Claim.determinants : Prop :=
  ∀ {K : Type*} [Field K] [Fintype K] {n : ℕ}, 0 < n → Odd (Fintype.card K) →
    ∀ b c : K, (∀ x y, poly n b x y ≠ 0 → poly n c x y ≠ 0) ↔ b = c

end TruthMines.Results.PlaneDiscriminants

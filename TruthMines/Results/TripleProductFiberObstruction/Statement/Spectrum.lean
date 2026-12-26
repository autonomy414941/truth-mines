/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Weil
public import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# Reciprocal Euler data and exceptional corrections

The two GL₄ inputs are unitary sums of two unramified twists of the same
quadratic induction. The last input is any unramified tempered parameter.
The full tensor is written as a direct sum of twists of a Hom space.

The evaluation uses the reverse characteristic polynomials on inertia
invariants from Core, on both the tensor and its contragredient. No lists
of roots or orders of vanishing enter the specification.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Core.NumberTheory
open Filter

/-- Parametrize the ordered torus by one twist and the product of the two.
Changing x keeps the product r fixed. -/
def inducing (x r : Circle) : Twists := ![x, r / x]

abbrev PairSpace := Four →ₗ[ℂ] Four

/-- First input tensored with the contragredient of the second. -/
def pair (ζ : Fifth) (z w : Twists) : Representation ℂ Tame PairSpace :=
  (first ζ w).ρ.linHom (first ζ z).ρ

/-- The whole triple tensor with arbitrary third rank k. -/
def triple {k : ℕ} (ζ : Fifth) (z w : Twists) (β : Fin k → Circle) : Artin ℂ Tame where
  V := Fin k → PairSpace
  ρ := blocks fun j => unramified (pair ζ z w) (β j)
  isOpen_ker := isOpen_discrete _

def euler (A : Artin ℂ Tame) : Polynomial ℂ :=
  A.eulerWith inertia frob frob_normalizes

/-- Finite exponential polynomials away from 19. Rational bases can have
arbitrary positive or negative valuation at any of the other primes.
This includes products of exceptional local Laurent polynomials after
restriction to a progression clearing fractional exponents. -/
def Away (a : ℕ → ℂ) : Prop :=
  ∃ (s : Finset ℚ) (c : ℚ → ℂ),
    (∀ r ∈ s, r ≠ 0 ∧ padicValRat 19 r = 0) ∧
    ∀ n, a n = ∑ r ∈ s, c r * (r : ℂ) ^ n

/-- Evaluate at u = dn in the convention L(u) = det(1 - 19⁻ᵘ F)⁻¹.
The reflected argument is 19^(u-1) on the contragredient. After
cross multiplication no value needs to be assigned at poles. Both
exceptional sums must be nonzero eventually. Even the sampling step
is independent for each input. -/
def Realizes (A : Artin ℂ Tame) (response : ℕ → ℂ) : Prop :=
  ∃ (d : ℕ) (a b : ℕ → ℂ) (e : ℤ), 0 < d ∧ Away a ∧ Away b ∧
    ∀ᶠ n in atTop, a n ≠ 0 ∧ b n ≠ 0 ∧
      response (d * n) * a n * (euler A.dual).eval ((19 : ℂ) ^ (d * n) / 19) =
        ((19 : ℂ) ^ e) ^ n * b n * (euler A).eval (((19 : ℂ) ^ (d * n))⁻¹)

/-- Candidates for further successful inputs after a single success at x.
There are at most 8(k+1) candidates for third rank k+1. If the w's agree
and the β's agree there are just the signs and Weyl interchange. -/
def candidates {k : ℕ} (x r : Circle) (w : Twists) (β : Fin (k+1) → Circle) :
    Finset Circle := by
  classical
  exact Finset.univ.image fun t : Fin 2 × Fin (k+1) × Bool × Bool =>
    let u := x * (w t.1) * β 0 / (w 0 * β t.2.1)
    let v := if t.2.2.1 then -u else u
    if t.2.2.2 then r / v else v

end TruthMines.Results.TripleProductFiberObstruction

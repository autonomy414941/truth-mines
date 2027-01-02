module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Set.Image
public import Mathlib.Order.Interval.Set.Basic

/-!
# Definitions and Claims for Nonuniversality of the Pointwise Polynomial Order

Defines the countable test order `Test` (finite and cofinite subsets of `ℕ × Bool` plus the two
rows), circle boundedness `Bounded`, pointwise realization `Realizes`, the proposed coefficient
set `Allowed`, and countable universality `Universal`, together with `Claim.unbounded`,
`Claim.no_embedding`, and `Claim.not_universal` answering Section 10 problem (1) of
Luchnikov, Wittebol, and Zuiddam (`arXiv:2512.05357`).
-/

@[expose] public noncomputable section

open Polynomial
open scoped Classical

namespace TruthMines.Order.PointwisePolynomialOrder

/-- Complex circle boundedness `‖p(z)‖ ≤ M` on `‖z‖ = t`. -/
def Bounded (p : ℝ[X]) (t M : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = t → ‖aeval z p‖ ≤ M

abbrev Atom := ℕ × Bool

def family : Set (Set Atom) :=
  (Set.range fun s : Finset Atom => (s : Set Atom)) ∪
  (Set.range fun s : Finset Atom => (s : Set Atom)ᶜ) ∪
  (Set.range fun b : Bool => {i : Atom | i.2 = b})

abbrev Test := ↥family

def Realizes (s t : ℝ) (F : Test → ℝ[X]) : Prop :=
  ∀ a b, a ≤ b ↔ ∀ x ∈ Set.Icc s t, (F a).eval x ≤ (F b).eval x

/-- The precise coefficient set proposed for the graph construction. -/
def Allowed (c : ℝ) : Prop := c = 0 ∨ c = 1 ∨ ∃ q : ℚ, 2 ≤ q ∧ c = q

/-- Countable universality of a pointwise polynomial order on `[s, t]`. -/
def Universal (s t : ℝ) (C : ℝ → Prop) : Prop :=
  ∀ (α : Type) [Preorder α] [Countable α], ∃ f : α → ℝ[X],
    (∀ a i, C ((f a).coeff i)) ∧
    ∀ a b, a ≤ b ↔ ∀ x ∈ Set.Icc s t, (f a).eval x ≤ (f b).eval x

/-- In any polynomial representation of the test order, the values on the complex circle of radius
`t` must be unbounded. -/
def Claim.unbounded : Prop :=
  ∀ {s t : ℝ}, 0 ≤ s → ∀ {F : Test → ℝ[X]}, Realizes s t F →
    ∀ (M : ℝ), 0 < M → (∀ a, Bounded (F a) t M) → False

/-- No representation exists even with arbitrary nonnegative real coefficients and unbounded
degrees. -/
def Claim.no_embedding : Prop :=
  ∀ {s t : ℝ}, 0 ≤ s → s < t → ∀ (F : Test → ℝ[X]),
    (∀ a i, 0 ≤ (F a).coeff i) → ¬ Realizes s t F

/-- Negative answer to the polynomial universality question on every interval `0 ≤ s < t`. -/
def Claim.not_universal : Prop :=
  ∀ {s t : ℝ}, 0 ≤ s → s < t → ¬ Universal s t Allowed

end TruthMines.Order.PointwisePolynomialOrder

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.LinearAlgebra.Span.Defs

/-! The exceptional intersection equations of a big divisor on a blowup.

The base form has already been identified with its dual in the base
equation. Each fiber has n+1 coordinates, indexed from zero and extended
by zero. For rows numbered from the bottom, the block coefficients in
column j are x times the indicator of a ≤ j+1 minus the indicator of a ≤ j.
No geometric existence or support theorem is assumed here. -/

@[expose] public section

namespace TruthMines.Results.BigDivisorKernel

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {ι : Type*} [Fintype ι] {n : ℕ}


/-- The numerator exponent is two more than the last column index. -/
def value (n : ℕ) (x : ℚ) : ℚ := x ^ (n+2) / (x-1)

/-- The reversed row of ones starting at a. -/
def suffixSum (n : ℕ) (y : ℕ → ℚ) (a : ℕ) : ℚ := ∑ j ∈ Ico a (n+1), y j

/-- Row a of the exceptional form, counting from the bottom. -/
def row (n : ℕ) (x : ℚ) (y : ℕ → ℚ) (a : ℕ) : ℚ :=
  x * suffixSum n y (a-1) - suffixSum n y a

/-- All equations of one exceptional block, with specified base evaluation t. -/
def Block (n : ℕ) (x t : ℚ) (y : ℕ → ℚ) : Prop :=
  (∀ j, n < j → y j = 0) ∧ row n x y 0 = x * t ∧
    ∀ a, a < n → row n x y (a+1) = 0

/-- Base equation and all exceptional equations. -/
def Kernel (n : ℕ) (x : ι → ℚ) (z : V) (f : V →ₗ[ℚ] ℚ)
    (v : V) (y : ι → ℕ → ℚ) : Prop :=
  v = (∑ i, x i * y i n) • z ∧ ∀ i, Block n (x i) (f v) (y i)

/-- A prescribed geometric sequence of suffix sums. -/
def sequence (n : ℕ) (x b : ℚ) (a : ℕ) : ℚ :=
  if a ≤ n then x ^ a * b else 0

/-- Consecutive differences of the geometric sequence. -/
def column (n : ℕ) (x b : ℚ) (a : ℕ) : ℚ :=
  sequence n x b a - sequence n x b (a+1)

/-- An exact equation for one block, including the singular case x=1. -/
def Claim.block : Prop :=
  ∀ (n : ℕ) (x t : ℚ) (y : ℕ → ℚ),
    Block n x t y ↔ ∃ b, (x-1)*b = x*t ∧ y = column n x b

/-- Outside the exceptional pole, a complete description of the radical. -/
def Claim.radical : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module ℚ V] {ι : Type*} [Fintype ι]
    (n : ℕ) (x : ι → ℚ), (∀ i, x i ≠ 1) →
    ∀ (z : V) (f : V →ₗ[ℚ] ℚ) (v : V) (y : ι → ℕ → ℚ),
      Kernel n x z f v y ↔
        v = ((∑ i, value n (x i)) * f v) • z ∧
          ∀ i, y i = column n (x i) (x i * f v / (x i-1))

/-- The degenerate one-center case needs no division. -/
def Claim.pole : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module ℚ V] (n : ℕ)
    (z : V) (f : V →ₗ[ℚ] ℚ) (v : V) (y : Fin 1 → ℕ → ℚ),
      Kernel n (fun _ => 1) z f v y ↔
        ∃ c : ℚ, c * f z = 0 ∧ v = c • z ∧ ∀ i, y i = column n 1 c

/-- At one or more poles the only free coordinates are their suffix sums.
For a nonzero base evaluation the sum of those parameters must vanish. -/
def Claim.poles : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module ℚ V] {ι : Type*} [Fintype ι]
    (n : ℕ) (x : ι → ℚ), (∃ i, x i = 1) →
    ∀ (z : V) (f : V →ₗ[ℚ] ℚ) (v : V) (y : ι → ℕ → ℚ),
      Kernel n x z f v y ↔
        ∃! b : ι → ℚ, (∀ i, x i ≠ 1 → b i = 0) ∧ (∑ i, b i) * f z = 0 ∧
          v = (∑ i, b i) • z ∧ ∀ i, y i = column n (x i) (b i)

/-- All rational right sides are obtained with two positive arguments,
with repetitions. No uniform bound on the number of repetitions is asserted. -/
def Claim.sums : Prop :=
  ∀ (n : ℕ) (q : ℚ), ∃ (m : ℕ) (x : Fin m → ℚ) (a : ℚ),
    0 < a ∧ a < 1 ∧ (∀ i, x i = 2 ∨ x i = a) ∧ ∑ i, value n (x i) = q

/-- A single parameter choice makes the radical project bijectively onto
the line through z, and reflects containment in every base subspace. -/
def Claim.realize : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module ℚ V] (n : ℕ)
    (z : V) (f : V →ₗ[ℚ] ℚ), z ≠ 0 →
    ∃ (m : ℕ) (x : Fin m → ℚ), (∀ i, 0 < x i) ∧
      (∀ c : ℚ, ∃! y, Kernel n x z f (c • z) y) ∧
      (∀ v y, Kernel n x z f v y → ∃! c : ℚ, v = c • z) ∧
      (∀ S : Submodule ℚ V, (∀ v y, Kernel n x z f v y → v ∈ S) ↔ z ∈ S)

end TruthMines.Results.BigDivisorKernel

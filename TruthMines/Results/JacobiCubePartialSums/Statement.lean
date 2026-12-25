module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Order.Real

/-!
# Definitions and Claims for Real Zeros of Partial Sums of Jacobi's Cube Identity

Defines Vishnyakova's partial-sum polynomial
`jacobiCubePartialSum n = ∑_{k=0}^n (-1)^k (2k+1) X^{k(k+1)} ∈ ℝ[X]`
and all headline claims settling AimPL Conjecture 8.1 and the properties of the positive zeros `ζ_n`.
-/

set_option autoImplicit false

open Polynomial Finset Filter Topology Set

@[expose] public section

namespace TruthMines.Results.JacobiCubePartialSums

/-- Vishnyakova's polynomial `p_n(z) = ∑_{k=0}^n (-1)^k (2k+1) z^{k(k+1)}`, the `n`-th partial sum
of Jacobi's cube identity in the variable `z = q^{1/2}`. -/
noncomputable def jacobiCubePartialSum (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C ((-1 : ℝ) ^ k * (2 * k + 1)) * X ^ (k * (k + 1))

/-- **Vishnyakova's conjecture on the partial sums of Jacobi's cube identity (AimPL Conjecture
8.1)**: the real polynomial `p_n(z) = ∑_{k=0}^n (-1)^k (2k+1) z^{k(k+1)}` has no real zeros when
`n` is even, and when `n` is odd its real zeros, counted with multiplicity, are exactly `ζ` and
`-ζ` for some `0 < ζ < 1`. -/
def VishnyakovaJacobiCubeConjecture : Prop :=
  ∀ n : ℕ, (Even n → (jacobiCubePartialSum n).roots = 0) ∧
    (Odd n → ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ (jacobiCubePartialSum n).roots = {ζ, -ζ})

/-- **The positive zeros of the odd partial sums**: there is a sequence `ζ_n` such that for odd
`n` the real zeros of `p_n` are exactly the simple zeros `±ζ_n` with `0 < ζ_n < 1`, and
`(2n+1) ζ_n^{2n} ≤ 2n - 1`, `ζ_n < ζ_{n+2}`, `ζ_1^2 = 1/3`, and `ζ_{2j+1} → 1`. -/
def JacobiCubePartialSumPositiveZeros : Prop :=
  ∃ ζ : ℕ → ℝ, (∀ n, Odd n → 0 < ζ n ∧ ζ n < 1 ∧ (jacobiCubePartialSum n).roots = {ζ n, -ζ n} ∧
      (2 * n + 1) * ζ n ^ (2 * n) ≤ 2 * n - 1 ∧ ζ n < ζ (n + 2)) ∧
    ζ 1 ^ 2 = 1 / 3 ∧ Tendsto (fun j => ζ (2 * j + 1)) atTop (𝓝 1)

/-- For even `n`, `p_n(z) > 0` for every real `z`. -/
def Claim.eval_pos_of_even : Prop :=
  ∀ {n : ℕ}, Even n → ∀ z : ℝ, 0 < (jacobiCubePartialSum n).eval z

/-- Vishnyakova's conjecture, even case: for even `n`, `p_n` has no real zeros. -/
def Claim.jacobiCubePartialSum_roots_of_even : Prop :=
  ∀ {n : ℕ}, Even n → (jacobiCubePartialSum n).roots = 0

/-- Vishnyakova's conjecture, odd case: for odd `n`, the real zeros of `p_n` are exactly
`±ζ` with `0 < ζ < 1`, both simple, and `p_n` is strictly decreasing on `[0, 1]`. -/
def Claim.jacobiCubePartialSum_roots_of_odd : Prop :=
  ∀ {n : ℕ}, Odd n →
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ (jacobiCubePartialSum n).roots = {ζ, -ζ} ∧
      StrictAntiOn (fun z => (jacobiCubePartialSum n).eval z) (Icc 0 1)

/-- At a positive zero `ζ` of `p_n` (`n ≥ 1`), `(2n+1) ζ^{2n} ≤ 2n - 1`. -/
def Claim.zero_sq_pow_le : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {ζ : ℝ}, 0 < ζ → (jacobiCubePartialSum n).eval ζ = 0 →
    (2 * n + 1) * ζ ^ (2 * n) ≤ 2 * n - 1

/-- `ζ_1^2 = 1/3`. -/
def Claim.zero_one_sq : Prop :=
  ∀ {ζ : ℝ}, (jacobiCubePartialSum 1).eval ζ = 0 → ζ ^ 2 = 1 / 3

/-- The positive zeros increase: `ζ_n < ζ_{n+2}` for odd `n`. -/
def Claim.zero_lt_zero_add_two : Prop :=
  ∀ {n : ℕ}, Odd n → ∀ {ζ ζ' : ℝ}, 0 < ζ →
    (jacobiCubePartialSum n).eval ζ = 0 → 0 < ζ' → (jacobiCubePartialSum (n + 2)).eval ζ' = 0 →
    ζ < ζ'

/-- The positive zeros tend to `1`: for every `z < 1`, all positive zeros of `p_n` exceed `z`
once `n` is large. -/
def Claim.eventually_lt_zero : Prop :=
  ∀ {z : ℝ}, z < 1 →
    ∃ N, ∀ n ≥ N, ∀ ζ : ℝ, 0 < ζ → (jacobiCubePartialSum n).eval ζ = 0 → z < ζ

/-- Sequence statement for the positive zeros `ζ_n`. -/
def Claim.exists_positive_zeros : Prop :=
  ∃ ζ : ℕ → ℝ, (∀ n, Odd n → 0 < ζ n ∧ ζ n < 1 ∧ (jacobiCubePartialSum n).roots = {ζ n, -ζ n} ∧
      (2 * n + 1) * ζ n ^ (2 * n) ≤ 2 * n - 1 ∧ ζ n < ζ (n + 2)) ∧
    ζ 1 ^ 2 = 1 / 3 ∧ Tendsto (fun j => ζ (2 * j + 1)) atTop (𝓝 1)

/-- AimPL Conjecture 8.1 (`VishnyakovaJacobiCubeConjecture`). -/
def Claim.vishnyakovaJacobiCubeConjecture : Prop :=
  VishnyakovaJacobiCubeConjecture

/-- Positive zeros summary (`JacobiCubePartialSumPositiveZeros`). -/
def Claim.jacobiCubePartialSumPositiveZeros : Prop :=
  JacobiCubePartialSumPositiveZeros

end TruthMines.Results.JacobiCubePartialSums

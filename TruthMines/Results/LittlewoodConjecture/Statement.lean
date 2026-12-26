module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup

/-!
# Statement: Littlewood's Conjecture, the Uniform Littlewood Constant, and the Multiplicative Dirichlet Spectrum

Specification for the four settled theorems on the uniform Littlewood constant `L(x, y)`
and Schleischitz's multiplicative Dirichlet spectrum `𝕊_UL`.
-/

@[expose] public section

namespace TruthMines.LittlewoodConjecture

/-- Distance from `x : ℝ` to the nearest integer: `‖x‖ = |x - round x|`. -/
noncomputable def nearestIntDist (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

/-- A pair of real numbers `(x, y)` satisfies Littlewood's conjecture if
`liminf_{q → ∞} q · ‖q x‖ · ‖q y‖ = 0`, expressed equivalently in elementary `ε`–`N` form. -/
def LittlewoodPair (x y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ q : ℕ,
    N ≤ q ∧ 1 ≤ q ∧ (q : ℝ) * nearestIntDist ((q : ℝ) * x) * nearestIntDist ((q : ℝ) * y) < ε

/-- **Littlewood's Conjecture (c. 1930)**:
For every pair of real numbers `x, y ∈ ℝ`, `liminf_{q → ∞} q · ‖q x‖ · ‖q y‖ = 0`. -/
def LittlewoodStatement : Prop :=
  ∀ x y : ℝ, LittlewoodPair x y

/-- Minimum two-factor simultaneous Diophantine product
`min_{1 ≤ q ≤ N} ‖q x‖ · ‖q y‖` over integer denominators `1 ≤ q ≤ N` (`0` when `N = 0`). -/
noncomputable def uniformLittlewoodMinNat (N : ℕ) (x y : ℝ) : ℝ :=
  if hN : 1 ≤ N then
    (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr hN)
      (fun q => nearestIntDist ((q : ℝ) * x) * nearestIntDist ((q : ℝ) * y))
  else 0

/-- Finite-scale uniform Littlewood functional
`F_Q(x, y) = Q · min_{1 ≤ q ≤ ⌊Q⌋} ‖q x‖ · ‖q y‖`. -/
noncomputable def uniformLittlewoodScale (Q x y : ℝ) : ℝ :=
  Q * uniformLittlewoodMinNat ⌊Q⌋₊ x y

/-- **Uniform Littlewood Constant**
`L(x, y) = limsup_{Q → ∞} F_Q(x, y) = limsup_{Q → ∞} Q · min_{1 ≤ q ≤ ⌊Q⌋} ‖q x‖ · ‖q y‖`
(Bandi–Fregoli–Kleinbock 2025; Schleischitz 2026; Moshchevitin 2026; Mirzadeh 2026, eq. (1.2)). -/
noncomputable def uniformLittlewoodConstant (x y : ℝ) : ℝ :=
  Filter.limsup (fun Q : ℝ => uniformLittlewoodScale Q x y) Filter.atTop

/-- The golden-ratio uniform Littlewood constant `2 / (3 + √5) = (3 - √5) / 2 ≈ 0.381966...`. -/
noncomputable def goldenLittlewoodConstant : ℝ :=
  2 / (3 + Real.sqrt 5)

/-- A real number `x` has **divergent convergent ratios** (satisfied by every irrational whose
continued-fraction partial quotients satisfy `a_n(x) → ∞`) if it admits rational approximations
`p_n / q_n` with `1 ≤ q_0`, strictly increasing denominators `q_n < q_{n+1}`,
`|q_n x - p_n| < 1 / q_{n+1}`, and `q_{n+1} / q_n → ∞`. -/
def HasDivergentConvergentRatios (x : ℝ) : Prop :=
  ∃ (p : ℕ → ℤ) (q : ℕ → ℕ),
    1 ≤ q 0 ∧
    StrictMono q ∧
    (∀ n : ℕ, |(q n : ℝ) * x - (p n : ℝ)| < 1 / (q (n + 1) : ℝ)) ∧
    ∀ B : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → B * (q n : ℝ) ≤ (q (n + 1) : ℝ)

/-- **Multiplicative Dirichlet Spectrum** (Schleischitz, `arXiv:2603.12611v1`, Section 10.1,
Problem 4): `𝕊_UL = { L(x, y) : (x, y) ∈ ℝ² } ⊆ [0, ∞)`. -/
def multiplicativeDirichletSpectrum : Set ℝ :=
  Set.range (fun p : ℝ × ℝ => uniformLittlewoodConstant p.1 p.2)

/-- **Exact `2 / 5` Global Finite-Scale Supremum (`Q ≥ 2`) and Universal Bound `L(x, y) ≤ 2 / 5`**. -/
def UniformLittlewoodExactTwoFifthsSupremum : Prop :=
  (∀ Q : ℝ, 2 ≤ Q → ∀ x y : ℝ,
    uniformLittlewoodScale Q x y ≤ (2 / 5) * (Q / ((⌊Q⌋₊ : ℝ) + 1)) ∧
      uniformLittlewoodScale Q x y < 2 / 5) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Q : ℝ, 2 ≤ Q ∧ ∃ x y : ℝ,
      2 / 5 - ε < uniformLittlewoodScale Q x y) ∧
    (∀ x y : ℝ, uniformLittlewoodConstant x y ≤ 2 / 5) ∧
    ∀ c : ℝ, 2 / 5 < c → {p : ℝ × ℝ | c ≤ uniformLittlewoodConstant p.1 p.2} = ∅

/-- **Conditional `2 / (3 + √5)` Uniform Littlewood Upper Bound Under Divergent Convergent Ratios**. -/
def UniformLittlewoodGoldenRatioBoundOnDivergentRatios : Prop :=
  ∀ x y : ℝ,
    HasDivergentConvergentRatios x ∨ HasDivergentConvergentRatios y →
      uniformLittlewoodConstant x y ≤ goldenLittlewoodConstant ∧
        goldenLittlewoodConstant = (3 - Real.sqrt 5) / 2

/-- **Continuum Golden-Ratio Interval in the Multiplicative Dirichlet Spectrum**
(Schleischitz `arXiv:2603.12611v1`, Section 10.1, Problem 4). -/
def MultiplicativeDirichletSpectrumGoldenInterval : Prop :=
  Set.Icc 0 goldenLittlewoodConstant ⊆ multiplicativeDirichletSpectrum ∧
    multiplicativeDirichletSpectrum ⊆ Set.Icc 0 (2 / 5) ∧
    goldenLittlewoodConstant ∈ multiplicativeDirichletSpectrum ∧
    (1 / 2 : ℝ) ∉ multiplicativeDirichletSpectrum ∧
    ∀ c a1 b1 a2 b2 : ℝ, 0 ≤ c → c ≤ goldenLittlewoodConstant → a1 < b1 → a2 < b2 →
      ∃ f : (ℕ → Bool) → ℝ × ℝ,
        Function.Injective f ∧
          ∀ ω : ℕ → Bool,
            (f ω).1 ∈ Set.Ioo a1 b1 ∧
            (f ω).2 ∈ Set.Ioo a2 b2 ∧
            uniformLittlewoodConstant (f ω).1 (f ω).2 = c ∧
            LittlewoodPair (f ω).1 (f ω).2

/-- **Exact `5 / 13` Step-3 Finite-Scale Supremum (`Q ≥ 5`), Universal Bound `L(x, y) ≤ 5 / 13`,
and Sharpened `[0, 5 / 13]` Enclosure of the Multiplicative Dirichlet Spectrum**. -/
def UniformLittlewoodStep3AndSpectrumBound : Prop :=
  (∀ Q : ℝ, 5 ≤ Q → ∀ x y : ℝ,
    uniformLittlewoodScale Q x y ≤ (5 / 13) * (Q / ((⌊Q⌋₊ : ℝ) + 1)) ∧
      uniformLittlewoodScale Q x y < 5 / 13) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Q : ℝ, 5 ≤ Q ∧ ∃ x y : ℝ,
      5 / 13 - ε < uniformLittlewoodScale Q x y) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ 3 → ∀ Q : ℝ, (Nat.fib (2 * r - 1) : ℝ) ≤ Q → ∀ x y : ℝ,
      uniformLittlewoodScale Q x y <
        (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ)) ∧
    (∀ x y : ℝ, uniformLittlewoodConstant x y ≤ 5 / 13) ∧
    multiplicativeDirichletSpectrum ⊆ Set.Icc 0 (5 / 13) ∧
    (2 / 5 : ℝ) ∉ multiplicativeDirichletSpectrum

/-! ## Open frontier questions -/

/-- **Littlewood's Conjecture (c. 1930)**:
For every pair of real numbers `(x, y) ∈ ℝ²`, `liminf_{q → ∞} q · ‖q x‖ · ‖q y‖ = 0`. -/
def ClassicalLittlewoodConjecture : Prop :=
  LittlewoodStatement

/-- **Exact Determination of the Multiplicative Dirichlet Spectrum**
(Schleischitz `arXiv:2603.12611v1`, Section 10.1, Problem 4, combined with Moshchevitin's
golden-ratio constant `arXiv:2605.26188v1`, Theorem 1):
`𝕊_UL = [0, 2 / (3 + √5)]`. Since `[0, 2 / (3 + √5)] ⊆ 𝕊_UL ⊆ [0, 5 / 13]` is settled by
`MultiplicativeDirichletSpectrumGoldenInterval` and `UniformLittlewoodStep3AndSpectrumBound`,
full equality reduces to excluding values in `(2 / (3 + √5), 5 / 13]` (with each higher step
`r ≥ 4` of the odd-Fibonacci staircase `F_{2r - 1} / F_{2r + 1} → (3 - √5) / 2` naturally
shrinking this remaining gap). -/
def MultiplicativeDirichletSpectrumExactGoldenIntervalConjecture : Prop :=
  multiplicativeDirichletSpectrum = Set.Icc 0 goldenLittlewoodConstant

/-- **Global Golden-Ratio Supremum Conjecture for the Uniform Littlewood Constant**
(project-posed question, motivated by Moshchevitin `arXiv:2605.26188v1`, Theorem 1):
`L(x, y) ≤ 2 / (3 + √5)` for every `(x, y) ∈ ℝ²` (matching Moshchevitin's global lower bound
`sup_{(x, y) ∈ ℝ²} L(x, y) ≥ 2 / (3 + √5)`). -/
def UniformLittlewoodGoldenRatioSupremumConjecture : Prop :=
  ∀ x y : ℝ, uniformLittlewoodConstant x y ≤ goldenLittlewoodConstant

/-- **Finite-Scale Odd-Fibonacci Staircase Conjecture for `F_Q(x, y)`**
(project-posed question):
For every `r ≥ 1`, every real scale `Q ≥ F_{2r - 1}`, and all `(x, y) ∈ ℝ²`,
`F_Q(x, y) < F_{2r - 1} / F_{2r + 1}` (settled in this package for `r = 1` on `Q ≥ 1` with bound
`1 / 2`, for `r = 2` on `Q ≥ 2` with supremum `2 / 5`, and for `r = 3` on `Q ≥ 5` with supremum
`5 / 13`). -/
def UniformLittlewoodFibonacciStaircaseConjecture : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ Q : ℝ, (Nat.fib (2 * r - 1) : ℝ) ≤ Q →
    ∀ x y : ℝ,
      uniformLittlewoodScale Q x y <
        (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ)

end TruthMines.LittlewoodConjecture

namespace TruthMines.Results.LittlewoodConjecture

open TruthMines.LittlewoodConjecture

def Claim.uniformLittlewoodExactTwoFifthsSupremum : Prop :=
  UniformLittlewoodExactTwoFifthsSupremum

def Claim.uniformLittlewoodGoldenRatioBoundOnDivergentRatios : Prop :=
  UniformLittlewoodGoldenRatioBoundOnDivergentRatios

def Claim.multiplicativeDirichletSpectrumGoldenInterval : Prop :=
  MultiplicativeDirichletSpectrumGoldenInterval

def Claim.uniformLittlewoodStep3AndSpectrumBound : Prop :=
  UniformLittlewoodStep3AndSpectrumBound

end TruthMines.Results.LittlewoodConjecture

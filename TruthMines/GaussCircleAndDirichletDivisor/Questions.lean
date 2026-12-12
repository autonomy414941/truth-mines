import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import TruthMines.Frontier
import TruthMines.GaussCircleAndDirichletDivisor.FibonacciLucasParityEquivalence

/-!
# Open Questions and Settled Structural Barriers on Gauss's Circle and Dirichlet's Divisor Problems

Collects settled pure-kernel refutations of iteration/dominance extrapolations and open frontier
conjectures connecting **Gauss's Circle Problem**, **Dirichlet's Divisor Problem**, and
fractional-part ratio sums of second- and third-order linear recurrences:

1. **Settled `@[open_question]` Refutations**:
   - `cubicConeArbitraryDepthExceedsNineSixteenths_false`: Refutes the hypothesis that adding
     4th, 5th, or arbitrarily many nested multiscale angle-grid subdivisions (`R ≥ 4`) to X. Hu's
     cubic-cone eighth-moment scheme (`arXiv:2612.02554v1`, §8 Step 6 & §10) can ever exceed the
     `9 / 16` saving exponent.
   - `wangSmallCapFormulaDominatesAtDegreeThree_false`: Refutes extending X. Wang's two-coordinate
     small-cap dominance theorem (`arXiv:2611.41762v1`, Corollary 1.2) below `d = 4` to `d = 3`.
2. **Open Frontier Conjectures**:
   - `gaussCircleQuarterExponentConjecture`: Hardy's `O(X^{1/4 + ε})` conjecture for
     `gaussCircleError X = N_C(X) - π X`.
   - `dirichletDivisorQuarterExponentConjecture`: Hardy's `O(X^{1/4 + ε})` conjecture for
     `dirichletDivisorError X = ∑_{1 ≤ n ≤ X} τ(n) - (X log X + (2 γ - 1) X)`.
   - `cloitreFibonacciUnifiedQuarterConjecture`: Unified `O(n^{1/4 + ε})` conjecture for Cloitre's
     generalized Fibonacci fractional-part sum `∑_{1 ≤ k ≤ n} {F_n^{(c)} / F_k^{(c)}}`
     (`arXiv:2607.20960v1`, Theorem 1.1 & Theorem 7.1).
   - `cloitreTribonacciHalfDensityConjecture`: Cloitre's §7 open problem (`arXiv:2607.20960v1`,
     p. 11) on the asymptotic density of the Tribonacci fractional-part sum
     `∑_{1 ≤ k ≤ n} {T_n / T_k}`.
-/

set_option autoImplicit false

namespace TruthMines.GaussCircleAndDirichletDivisor

open TruthMines

/-- **Refuted Hypothesis (Unlimited Multiscale Iteration on the Cubic Cone)**:
Can increasing the multiscale nesting depth `R ≥ 1` in X. Hu's cubic-cone eighth-moment strip
recursion (`arXiv:2612.02554v1`, §8 Step 6 & §10) yield a saving exponent `e 1 > 9 / 16`? -/
@[open_question, search_keys "Xiyu Hu" "2612.02554" "cubic cone" "multiscale" "circle problem"]
def cubicConeArbitraryDepthExceedsNineSixteenths : Prop :=
  ∃ (R : ℕ) (a u e : ℕ → ℝ),
    1 ≤ R ∧
    IsCubicFreezeSchedule R a ∧
    IsDegreeVanishingRecursion 3 R a u e ∧
    (9 / 16 : ℝ) < e 1

theorem cubicConeArbitraryDepthExceedsNineSixteenths_false :
    ¬ cubicConeArbitraryDepthExceedsNineSixteenths := by
  rintro ⟨R, a, u, e, hR, ha, hrec, hgt⟩
  have hle := cubic_cone_all_depth_saving_le_nine_sixteenths hR ha hrec
  linarith

/-- **Refuted Hypothesis (Degree-`3` Extension of Small-Cap Two-Coordinate Dominance)**:
Does X. Wang's small-cap decoupling exponent-pair formula `(k_d, ℓ_d)` strictly dominate
Heath-Brown's Weyl-differencing pair `(p_{d+1}, q_{d+1})` in both coordinates for all `d ≥ 3`
(`arXiv:2611.41762v1`, Corollary 1.2)? -/
@[open_question, search_keys "Xiangyu Wang" "2611.41762" "small cap decoupling" "Heath-Brown exponent pairs"]
def wangSmallCapFormulaDominatesAtDegreeThree : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    (wangSmallCapPair d).1 < (heathBrownPair (d + 1)).1 ∧
    (wangSmallCapPair d).2 < (heathBrownPair (d + 1)).2

theorem wangSmallCapFormulaDominatesAtDegreeThree_false :
    ¬ wangSmallCapFormulaDominatesAtDegreeThree := by
  intro h
  have h3 := (h 3 (le_refl 3)).2
  have hrev := wangSmallCapPair_second_coord_reverses_at_three
  linarith

/-- **Gauss's Circle Problem (`1 / 4` Conjecture)**:
For every `ε > 0`, `Δ_C(X) = N_C(X) - π X = O(X^{1/4 + ε})` as `X → ∞`. -/
@[open_question, search_keys "Gauss circle problem" "Hardy 1/4 conjecture" "gaussCircleError" "lattice points in a circle"]
def gaussCircleQuarterExponentConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Asymptotics.IsBigO Filter.atTop gaussCircleError (fun X : ℝ => X ^ ((1 / 4 : ℝ) + ε))

/-- **Dirichlet's Divisor Problem (`1 / 4` Conjecture)**:
For every `ε > 0`, `Δ_H(X) = ∑_{1 ≤ n ≤ X} τ(n) - (X log X + (2 γ - 1) X) = O(X^{1/4 + ε})` as
`X → ∞`. -/
@[open_question, search_keys "Dirichlet divisor problem" "dirichletDivisorError" "summatory divisor function" "1/4 exponent"]
def dirichletDivisorQuarterExponentConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Asymptotics.IsBigO Filter.atTop dirichletDivisorError (fun X : ℝ => X ^ ((1 / 4 : ℝ) + ε))

/-- Generalized Fibonacci fractional-part sum `ℱ_c(n) = ∑_{1 ≤ k ≤ n} {F_n^{(c)} / F_k^{(c)}}`
(`arXiv:2607.20960v1`, Eq. (1.1) & §7). -/
noncomputable def genFibFractSum (c : ℤ) (n : ℕ) : ℝ :=
  (Finset.Icc 1 n).sum (fun k => Int.fract ((genFib c n : ℝ) / (genFib c k : ℝ)))

/-- **Cloitre's Unified Generalized Fibonacci `1 / 4` Conjecture**
(`arXiv:2607.20960v1`, Corollary 1.2 & Theorem 7.1):
For every integer parameter `c ≥ 1` and every `ε > 0`, the remainder of
`ℱ_c(n) = ∑_{1 ≤ k ≤ n} {F_n^{(c)} / F_k^{(c)}}` around `(π / 8) n` (for odd `n`) and
`(3 log 2 / 4) n` (for even `n`) satisfies `O(n^{1/4 + ε})` simultaneously, unifying the `1 / 4`
conjectures for Gauss's Circle Problem and Dirichlet's Divisor Problem in a single sum. -/
@[open_question, search_keys "Benoit Cloitre" "2607.20960" "Fibonacci Dirichlet Gauss" "fractional parts of Fibonacci ratios"]
def cloitreFibonacciUnifiedQuarterConjecture : Prop :=
  ∀ c : ℤ, 1 ≤ c → ∀ ε : ℝ, 0 < ε →
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ =>
        genFibFractSum c n -
          (if n % 2 = 1 then (Real.pi / 8) * (n : ℝ) else (3 * Real.log 2 / 4) * (n : ℝ)))
      (fun n : ℕ => (n : ℝ) ^ ((1 / 4 : ℝ) + ε))

/-- Tribonacci fractional-part ratio sum `𝒯(n) = ∑_{1 ≤ k ≤ n} {T_n / T_k}`
(`arXiv:2607.20960v1`, §7, p. 11). -/
noncomputable def tribonacciFractSum (n : ℕ) : ℝ :=
  (Finset.Icc 1 n).sum (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)))

/-- **Cloitre's §7 Tribonacci Fractional-Part Density Conjecture**
(`arXiv:2607.20960v1`, §7, p. 11):
Does `𝒯(n) = ∑_{1 ≤ k ≤ n} {T_n / T_k}` satisfy `𝒯(n) = (1 / 2) n + o(n)` as `n → ∞`, eliminating
the odd/even `(π / 8, (3 log 2) / 4)` parity split of order-`2` recurrences once the two-sided
Cayley–Hamilton remainder `-S_{n - k} T(2 k - n) + T(3 k - 2 n)` crosses the `k = (2 / 5) n`
phase transition? -/
@[open_question, search_keys "Benoit Cloitre" "2607.20960" "Tribonacci fractional parts" "companion matrix"]
def cloitreTribonacciHalfDensityConjecture : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun n : ℕ => tribonacciFractSum n - (1 / 2 : ℝ) * (n : ℝ))
    (fun n : ℕ => (n : ℝ))

end TruthMines.GaussCircleAndDirichletDivisor

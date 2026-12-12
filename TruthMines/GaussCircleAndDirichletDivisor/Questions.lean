import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import TruthMines.Frontier
import TruthMines.GaussCircleAndDirichletDivisor.CubicConeMultiscaleAndSaddleBarriers
import TruthMines.GaussCircleAndDirichletDivisor.TribonacciFractionalPartAsymptotics

/-!
# Open Frontier Conjectures on Gauss's Circle Problem, Dirichlet's Divisor Problem, and Recurrence Ratio Sums

Records the four external open conjectures central to `TruthMines.GaussCircleAndDirichletDivisor`:
1. `gaussCircleQuarterExponentConjecture`: Hardy's `O(X^{1/4 + ε})` conjecture for
   `gaussCircleError X = N_C(X) - π X`.
2. `dirichletDivisorQuarterExponentConjecture`: Hardy's `O(X^{1/4 + ε})` conjecture for
   `dirichletDivisorError X = ∑_{1 ≤ n ≤ X} τ(n) - (X log X + (2 γ - 1) X)`.
3. `cloitreFibonacciUnifiedQuarterConjecture`: Cloitre's unified `O(n^{1/4 + ε})` conjecture for
   generalized Fibonacci fractional-part sums `∑_{1 ≤ k ≤ n} {F_n^{(c)} / F_k^{(c)}}`
   (`arXiv:2607.20960v1`, Corollary 1.2 & Theorem 7.1).
4. `cloitreTribonacciHalfDensityConjecture`: Cloitre's §7 open problem (`arXiv:2607.20960v1`,
   p. 11) asking whether `𝒯(n) = ∑_{1 ≤ k ≤ n} {T_n / T_k} = (1 / 2) n + o(n)` — reduced
   equivalently in `TribonacciFractionalPartAsymptotics.lean` (`cloitreTribonacci_lower_2_div_5_iff`
   below) to the strictly smaller lower two-fifths sum `∑_{1 ≤ k ≤ ⌊2 n / 5⌋} {T_n / T_k} = (1 / 5) n + o(n)`.
-/

set_option autoImplicit false

namespace TruthMines.GaussCircleAndDirichletDivisor

open TruthMines Filter Topology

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
`(3 log 2 / 4) n` (for even `n`) satisfies `O(n^{1/4 + ε})` simultaneously. -/
@[open_question, search_keys "Benoit Cloitre" "2607.20960" "Fibonacci Dirichlet Gauss" "fractional parts of Fibonacci ratios"]
def cloitreFibonacciUnifiedQuarterConjecture : Prop :=
  ∀ c : ℤ, 1 ≤ c → ∀ ε : ℝ, 0 < ε →
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ =>
        genFibFractSum c n -
          (if n % 2 = 1 then (Real.pi / 8) * (n : ℝ) else (3 * Real.log 2 / 4) * (n : ℝ)))
      (fun n : ℕ => (n : ℝ) ^ ((1 / 4 : ℝ) + ε))

/-- **Cloitre's §7 Tribonacci Fractional-Part Density Problem**
(`arXiv:2607.20960v1`, §7, p. 11):
Does `𝒯(n) = ∑_{1 ≤ k ≤ n} {T_n / T_k}` satisfy `𝒯(n) = (1 / 2) n + o(n)` as `n → ∞`? -/
@[open_question, search_keys "Benoit Cloitre" "2607.20960" "Tribonacci fractional parts" "companion matrix"]
def cloitreTribonacciHalfDensityConjecture : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun n : ℕ => tribonacciFractSum n - (1 / 2 : ℝ) * (n : ℝ))
    (fun n : ℕ => (n : ℝ))

/-- **Exact Non-Weakening Reduction of Cloitre's §7 Tribonacci Problem to `(0, 2 n / 5]`**:
Since `(1 / n) ∑_{⌊2 n / 5⌋ < k ≤ n} {T_n / T_k} → 3 / 10` unconditionally
(`tribonacciFractSum_above_2_div_5_tendsto`), Cloitre's conjecture `𝒯(n) = (1 / 2) n + o(n)` is
equivalent to `(1 / n) ∑_{1 ≤ k ≤ ⌊2 n / 5⌋} {T_n / T_k} → 1 / 5`. -/
theorem cloitreTribonacci_lower_2_div_5_iff :
    cloitreTribonacciHalfDensityConjecture ↔
      Tendsto
        (fun n : ℕ =>
          ((Finset.Icc 1 (2 * n / 5)).sum
            (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)))) / (n : ℝ))
        atTop (nhds (1 / 5 : ℝ)) :=
  tribonacciFractSum_lower_2_div_5_reduction

end TruthMines.GaussCircleAndDirichletDivisor

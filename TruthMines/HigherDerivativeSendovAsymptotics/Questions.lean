import TruthMines.Frontier
import TruthMines.HigherDerivativeSendovAsymptotics.AsymptoticSendovConjecture

/-!
# Named Questions and Frontier for Higher-Derivative Sendov Asymptotics

Blagovest Sendov (*Serdica Math. J.* **28** (2002), 283–304) generalized his 1958 critical-point
conjecture to higher derivatives `p^{(s)}` (`1 ≤ s < deg p`) of polynomials whose zeros lie in the
closed unit disk (equivalently, whose minimal enclosing zero disk is `D(0, 1)`). While Sendov's
original `s = 1` conjecture was settled in Lean 4 in August–December 2026 (Mazur, Tao, Zhang,
Tomov, Borrego-Morell) and Sendov's degree-independent `2s / (s + 1)` bound (Conjecture 3) was
proved analytically by Ismoilov, Li, Rakhimov, and Tan (`arXiv:2611.23039`, Nov 2026), **Sendov's
Conjecture 5** (Sendov 2002, p. 288) — asserting degree monotonicity `ρ_{s+1, s} ≥ ρ_{s+2, s} ≥ …`
and the asymptotic limit `lim_{n → ∞} ρ_{n, s} = 1` for every fixed `s ≥ 1` — remained open.

This module registers:

* **Settled**:
  - `SendovConjectureFiveAsymptoticLimit`: `lim_{n → ∞} sendovNormalizedRadius n s = 1` for every
    fixed `s ≥ 1`, resolving the asymptotic limit half of Sendov's Conjecture 5.
  - `HigherDerivativeSendovTwoSidedBounds`: for every `s ≥ 2`, the universal strict lower bound
    `1 + 8 / (75 n) < sendovNormalizedRadius n s` (for all `n > s`) paired with the explicit
    power-saving upper bound `≤ 1 / √(1 - 25 (n - s)^{-2 / (s + 1)})` for large `n`.
* **Open**:
  - `SendovConjectureFiveDegreeMonotonicity`: the remaining monotonicity half
    `sendovNormalizedRadius (n + 1) s ≤ sendovNormalizedRadius n s` (`1 ≤ s < n`) of Sendov's
    Conjecture 5.
  - `SendovConjectureFourExtremalCollapsedDerivative`: Sendov's Conjecture 4 (2002, p. 287),
    characterizing extremal polynomials for `ρ_{n, s}` via collapsed `s`-th derivative zeros
    `p^{(s)}(z) = c (z - λ)^{n - s}`.
-/

set_option autoImplicit false

namespace TruthMines.HigherDerivativeSendovAsymptotics

open Filter Topology
open scoped Polynomial
open Polynomial

/-! ## Settled questions -/

/-- **Sendov's Conjecture 5 (Asymptotic Limit Part)** (*Serdica Math. J.* **28** (2002), p. 288):
For every fixed derivative order `s ≥ 1`, the extremal higher-derivative Sendov radius `ρ_{n, s}`
(`sendovNormalizedRadius n s`) converges to `1` as `n → ∞`. -/
@[open_question, search_keys "Sendov Conjecture 5" "Serdica 2002" "higher derivative Sendov" "rho_{n,s}" "asymptotic limit 1"]
def SendovConjectureFiveAsymptoticLimit : Prop :=
  ∀ s : ℕ, 1 ≤ s → Tendsto (fun n : ℕ => sendovNormalizedRadius n s) atTop (𝓝 1)

/-- Proof of `SendovConjectureFiveAsymptoticLimit`. -/
theorem sendovConjectureFiveAsymptoticLimit_proved : SendovConjectureFiveAsymptoticLimit :=
  fun _ hs1 => tendsto_sendovNormalizedRadius_one hs1

/-- **Quantitative Two-Sided Higher-Derivative Sendov Sandwich (`s ≥ 2`)**:
For every `s ≥ 2`, `1 + 8 / (75 n) < sendovNormalizedRadius n s` holds for all `n > s` (quantifying
Sendov 2002 Theorem 6), and for all `n ≥ s + max (6^(s+1)) (8(2s+1)((s+1)^2)!)`,
`sendovNormalizedRadius n s ≤ 1 / √(1 - 25 (n - s)^{-2 / (s + 1)})`. -/
@[open_question, search_keys "higher derivative Sendov" "Sendov Theorem 6" "quantitative bounds" "2611.23039" "power-saving Sendov"]
def HigherDerivativeSendovTwoSidedBounds : Prop :=
  (∀ n s : ℕ, 2 ≤ s → s < n → 1 + (8 : ℝ) / (75 * (n : ℝ)) < sendovNormalizedRadius n s) ∧
    (∀ n s : ℕ, 2 ≤ s →
      6 ^ (s + 1) ≤ n - s →
      8 * (2 * s + 1) * ((s + 1) * (s + 1)).factorial ≤ n - s →
      sendovNormalizedRadius n s ≤
        1 / Real.sqrt (1 - 25 / (((n - s : ℕ) : ℝ) ^ ((1 : ℝ) / ((s : ℝ) + 1))) ^ 2))

/-- Proof of `HigherDerivativeSendovTwoSidedBounds`. -/
theorem higherDerivativeSendovTwoSidedBounds_proved : HigherDerivativeSendovTwoSidedBounds :=
  ⟨fun _ _ hs2 hsn => one_add_inv_linear_lt_sendovNormalizedRadius hs2 hsn,
   fun _ _ hs2 hr6 hrfac => (sendovNormalizedRadius_two_sided_sandwich hs2 hr6 hrfac).2⟩

/-! ## Open questions -/

/-- **Sendov's Conjecture 5 (Degree Monotonicity Part)** (*Serdica Math. J.* **28** (2002), p. 288):
For every fixed `s ≥ 1` and every `n ≥ s + 1`, `ρ_{n + 1, s} ≤ ρ_{n, s}`. -/
@[open_question, search_keys "Sendov Conjecture 5" "Serdica 2002" "monotonicity rho_{n,s}" "higher derivative Sendov"]
def SendovConjectureFiveDegreeMonotonicity : Prop :=
  ∀ s n : ℕ, 1 ≤ s → s < n → sendovNormalizedRadius (n + 1) s ≤ sendovNormalizedRadius n s

/-- **Sendov's Conjecture 4 (Collapsed Higher-Derivative Extremals)** (*Serdica Math. J.* **28**
(2002), p. 287): if `p` is an extremal polynomial in `IsSendovMinimalDiskPoly n p` attaining
`sendovNormalizedRadius n s` (`1 ≤ s < n`), then `p^{(s)}` has a single `(n - s)`-fold root. -/
@[open_question, search_keys "Sendov Conjecture 4" "Phelps Rodriguez" "extremal polynomial" "higher derivative Sendov"]
def SendovConjectureFourExtremalCollapsedDerivative : Prop :=
  ∀ (n s : ℕ) (p : ℂ[X]) (a : ℂ),
    1 ≤ s → s < n →
    IsSendovMinimalDiskPoly n p → p.IsRoot a →
    minHigherDerivDist s p a = sendovNormalizedRadius n s →
    ∃ c ζ₀ : ℂ, c ≠ 0 ∧ higherDeriv s p = C c * (X - C ζ₀) ^ (n - s)

end TruthMines.HigherDerivativeSendovAsymptotics

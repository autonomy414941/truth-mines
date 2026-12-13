import TruthMines.Frontier
import TruthMines.LittlewoodConjecture.OddFibonacciStep3AndSpectrumBound

/-!
# Registered Frontier Questions and Settled Theorems: Littlewood's Conjecture, the Uniform Littlewood Constant, and the Multiplicative Dirichlet Spectrum

This module registers four settled theorems advancing the theory of the uniform Littlewood
constant `L(x, y)` and Schleischitz's multiplicative Dirichlet spectrum
`𝕊_UL = { L(x, y) : (x, y) ∈ ℝ² }` (Bandi–Fregoli–Kleinbock 2025; Schleischitz 2026;
Moshchevitin 2026; Mirzadeh 2026), together with Littlewood's classical conjecture
(`ClassicalLittlewoodConjecture`), Schleischitz's exact determination problem for `𝕊_UL`
(`MultiplicativeDirichletSpectrumExactGoldenIntervalConjecture`), and two project-posed frontier
questions (`UniformLittlewoodGoldenRatioSupremumConjecture` and
`UniformLittlewoodFibonacciStaircaseConjecture`), using `@[open_question, search_keys ...]`.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Settled questions -/

/-- **Exact `2 / 5` Global Finite-Scale Supremum (`Q ≥ 2`) and Universal Bound `L(x, y) ≤ 2 / 5`**:
For every `Q ≥ 2` and `(x, y) ∈ ℝ²`, `F_Q(x, y) ≤ (2 / 5) · Q / (⌊Q⌋ + 1) < 2 / 5`, with exact
supremum `2 / 5` approached as `Q → 5⁻` at `(1 / 5, 2 / 5)` (whereas on `1 ≤ Q < 2`,
`F_Q(x, y) ≤ Q / 4 < 1 / 2` with `F_Q(1 / 2, 1 / 2) = Q / 4`), yielding `L(x, y) ≤ 2 / 5` for all
`(x, y) ∈ ℝ²` and `E_c = ∅` for all `c > 2 / 5` (sharpening Mirzadeh `arXiv:2611.17189v1`,
eq. (1.9)'s universal bound `1 / 2`). -/
@[open_question, search_keys "uniform Littlewood constant" "Mirzadeh 2611.17189" "Moshchevitin 2605.26188" "Schleischitz 2603.12611" "superlevel sets"]
def UniformLittlewoodExactTwoFifthsSupremum : Prop :=
  (∀ Q : ℝ, 2 ≤ Q → ∀ x y : ℝ,
    uniformLittlewoodScale Q x y ≤ (2 / 5) * (Q / ((⌊Q⌋₊ : ℝ) + 1)) ∧
      uniformLittlewoodScale Q x y < 2 / 5) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Q : ℝ, 2 ≤ Q ∧ ∃ x y : ℝ,
      2 / 5 - ε < uniformLittlewoodScale Q x y) ∧
    (∀ x y : ℝ, uniformLittlewoodConstant x y ≤ 2 / 5) ∧
    ∀ c : ℝ, 2 / 5 < c → {p : ℝ × ℝ | c ≤ uniformLittlewoodConstant p.1 p.2} = ∅

theorem uniformLittlewoodExactTwoFifthsSupremum_proved :
    UniformLittlewoodExactTwoFifthsSupremum :=
  ⟨fun _ hQ x y =>
      ⟨uniformLittlewoodScale_le_two_fifths hQ x y,
        uniformLittlewoodScale_lt_two_fifths hQ x y⟩,
    fun _ hε => exists_uniformLittlewoodScale_gt_two_fifths_sub hε,
    uniformLittlewoodConstant_le_two_fifths,
    fun _ hc => uniformLittlewood_superlevel_empty hc⟩

/-- **Conditional `2 / (3 + √5)` Uniform Littlewood Upper Bound Under Divergent Convergent Ratios**:
Whenever either `x` or `y` admits rational approximations `p_n / q_n` (`1 ≤ q_0`, `q_n < q_{n+1}`)
with `|q_n α - p_n| < 1 / q_{n+1}` and `q_{n+1} / q_n → ∞` (which includes every irrational whose
continued-fraction partial quotients diverge `a_n → ∞`),
`L(x, y) ≤ 2 / (3 + √5) = (3 - √5) / 2`, whose constant coincides numerically with Moshchevitin's
(`arXiv:2605.26188v1`, Theorem 1) global lower-bound constant `2 / (3 + √5)` on `ℝ²` (attainment
within `HasDivergentConvergentRatios` itself is not claimed). -/
@[open_question, search_keys "uniform Littlewood constant" "2/(3+sqrt(5))" "Moshchevitin 2605.26188" "divergent partial quotients"]
def UniformLittlewoodGoldenRatioBoundOnDivergentRatios : Prop :=
  ∀ x y : ℝ,
    HasDivergentConvergentRatios x ∨ HasDivergentConvergentRatios y →
      uniformLittlewoodConstant x y ≤ goldenLittlewoodConstant ∧
        goldenLittlewoodConstant = (3 - Real.sqrt 5) / 2

theorem uniformLittlewoodGoldenRatioBoundOnDivergentRatios_proved :
    UniformLittlewoodGoldenRatioBoundOnDivergentRatios :=
  fun _ _ h => ⟨uniformLittlewoodConstant_le_golden_of_divergent h, goldenLittlewoodConstant_eq⟩

/-- **Golden-Ratio Continuum Interval in the Multiplicative Dirichlet Spectrum and Dense Exact
Level Sets** (advancing Schleischitz `arXiv:2603.12611v1`, Section 10.1, Problem 4, and sharpening
Moshchevitin `arXiv:2605.26188v1`, Theorem 1 from `≥` to `=`):
The multiplicative Dirichlet spectrum `𝕊_UL = { L(x, y) : (x, y) ∈ ℝ² }` satisfies
`[0, 2 / (3 + √5)] = [0, (3 - √5) / 2] ⊆ 𝕊_UL ⊆ [0, 2 / 5]` (in particular `2 / (3 + √5) ∈ 𝕊_UL`
and `1 / 2 ∉ 𝕊_UL`, refuting Schleischitz's Problem 4 suggestion that `𝕊_UL` might equal
`[0, 1 / 2]`), and for every target `c ∈ [0, 2 / (3 + √5)]` and every non-empty open rectangle
`(a₁, b₁) × (a₂, b₂) ⊆ ℝ²`, there exists an injective Cantor embedding
`f : (ℕ → Bool) → ℝ × ℝ` into `(a₁, b₁) × (a₂, b₂)` on which `L((f ω).1, (f ω).2) = c` and
`LittlewoodPair (f ω).1 (f ω).2` hold simultaneously. -/
@[open_question, search_keys "multiplicative Dirichlet spectrum" "Schleischitz 2603.12611" "Problem 4" "Moshchevitin 2605.26188" "uniform Littlewood constant"]
def MultiplicativeDirichletSpectrumGoldenInterval : Prop :=
  Set.Icc 0 goldenLittlewoodConstant ⊆ multiplicativeDirichletSpectrum ∧
    multiplicativeDirichletSpectrum ⊆ Set.Icc 0 (2 / 5) ∧
    goldenLittlewoodConstant ∈ multiplicativeDirichletSpectrum ∧
    (1 / 2 : ℝ) ∉ multiplicativeDirichletSpectrum ∧
    ∀ c a1 b1 a2 b2 : ℝ,
      0 ≤ c → c ≤ goldenLittlewoodConstant → a1 < b1 → a2 < b2 →
        ∃ f : (ℕ → Bool) → ℝ × ℝ,
          Function.Injective f ∧
          ∀ ω : ℕ → Bool,
            (f ω).1 ∈ Set.Ioo a1 b1 ∧
            (f ω).2 ∈ Set.Ioo a2 b2 ∧
            uniformLittlewoodConstant (f ω).1 (f ω).2 = c ∧
            LittlewoodPair (f ω).1 (f ω).2

theorem multiplicativeDirichletSpectrumGoldenInterval_proved :
    MultiplicativeDirichletSpectrumGoldenInterval :=
  ⟨Icc_golden_subset_multiplicativeDirichletSpectrum,
    multiplicativeDirichletSpectrum_subset_Icc,
    goldenLittlewoodConstant_mem_multiplicativeDirichletSpectrum,
    half_notMem_multiplicativeDirichletSpectrum,
    fun _ _ _ _ _ hc0 hc_hi h1 h2 =>
      exists_cantor_embedding_exact_level_and_littlewood hc0 hc_hi h1 h2⟩

/-- **Exact `5 / 13` Step-3 Finite-Scale Supremum (`Q ≥ 5`), Universal Bound `L(x, y) ≤ 5 / 13`,
and Sharpened `[0, 5 / 13]` Enclosure of the Multiplicative Dirichlet Spectrum** (reducing the
undetermined upper gap `(2 / (3 + √5), 2 / 5]` in Schleischitz `arXiv:2603.12611v1`, Section 10.1,
Problem 4 by `85.31%`, and settling step `r = 3` of the odd-Fibonacci staircase):
For every `Q ≥ 5` and `(x, y) ∈ ℝ²`, `F_Q(x, y) ≤ (5 / 13) · Q / (⌊Q⌋ + 1) < 5 / 13`, with exact
supremum `5 / 13` approached as `Q → 13⁻` at `(1 / 13, 5 / 13)` (verifying
`F_Q(x, y) < F_{2r - 1} / F_{2r + 1}` for all `1 ≤ r ≤ 3` and `Q ≥ F_{2r - 1}`), yielding
`L(x, y) ≤ 5 / 13` for all `(x, y) ∈ ℝ²`, `𝕊_UL ⊆ [0, 5 / 13]`, and `2 / 5 ∉ 𝕊_UL`. -/
@[open_question, search_keys "multiplicative Dirichlet spectrum" "Schleischitz 2603.12611" "Problem 4" "5/13" "Fibonacci staircase"]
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

theorem uniformLittlewoodStep3AndSpectrumBound_proved :
    UniformLittlewoodStep3AndSpectrumBound :=
  ⟨fun _ hQ x y =>
      ⟨uniformLittlewoodScale_le_5_div_13 hQ x y,
        uniformLittlewoodScale_lt_5_div_13 hQ x y⟩,
    fun _ hε => exists_uniformLittlewoodScale_gt_5_div_13_sub hε,
    fun _ hr1 hr3 _ hQ x y => uniformLittlewoodFibonacciStaircase_le_3 hr1 hr3 hQ x y,
    uniformLittlewoodConstant_le_5_div_13,
    multiplicativeDirichletSpectrum_subset_Icc_5_div_13,
    two_fifths_notMem_multiplicativeDirichletSpectrum⟩

/-! ## Open frontier questions -/

/-- **Littlewood's Conjecture (c. 1930)**:
For every pair of real numbers `(x, y) ∈ ℝ²`, `liminf_{q → ∞} q · ‖q x‖ · ‖q y‖ = 0`. -/
@[open_question, search_keys "Littlewood conjecture" "multiplicative Diophantine approximation" "Einsiedler Katok Lindenstrauss"]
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
@[open_question, search_keys "multiplicative Dirichlet spectrum" "Schleischitz 2603.12611" "Problem 4" "2/(3+sqrt(5))"]
def MultiplicativeDirichletSpectrumExactGoldenIntervalConjecture : Prop :=
  multiplicativeDirichletSpectrum = Set.Icc 0 goldenLittlewoodConstant

/-- **Global Golden-Ratio Supremum Conjecture for the Uniform Littlewood Constant**
(project-posed question, motivated by Moshchevitin `arXiv:2605.26188v1`, Theorem 1):
`L(x, y) ≤ 2 / (3 + √5)` for every `(x, y) ∈ ℝ²` (matching Moshchevitin's global lower bound
`sup_{(x, y) ∈ ℝ²} L(x, y) ≥ 2 / (3 + √5)`). -/
@[open_question, search_keys "uniform Littlewood constant supremum" "2/(3+sqrt(5))" "Moshchevitin 2605.26188" "Bandi Fregoli Kleinbock 2504.02258"]
def UniformLittlewoodGoldenRatioSupremumConjecture : Prop :=
  ∀ x y : ℝ, uniformLittlewoodConstant x y ≤ goldenLittlewoodConstant

/-- **Finite-Scale Odd-Fibonacci Staircase Conjecture for `F_Q(x, y)`**
(project-posed question):
For every `r ≥ 1`, every real scale `Q ≥ F_{2r - 1}`, and all `(x, y) ∈ ℝ²`,
`F_Q(x, y) < F_{2r - 1} / F_{2r + 1}` (settled in this package for `r = 1` on `Q ≥ 1` with bound
`1 / 2`, for `r = 2` on `Q ≥ 2` with supremum `2 / 5`, and for `r = 3` on `Q ≥ 5` with supremum
`5 / 13`). -/
@[open_question, search_keys "uniform Littlewood scale" "Fibonacci staircase" "F_{2r-1}/F_{2r+1}" "Moshchevitin 2605.26188"]
def UniformLittlewoodFibonacciStaircaseConjecture : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ Q : ℝ, (Nat.fib (2 * r - 1) : ℝ) ≤ Q →
    ∀ x y : ℝ,
      uniformLittlewoodScale Q x y <
        (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ)

end TruthMines.LittlewoodConjecture

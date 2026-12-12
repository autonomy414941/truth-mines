# Littlewood's Conjecture, the Uniform Littlewood Constant, and the Multiplicative Dirichlet Spectrum (`TruthMines.LittlewoodConjecture`)

Pure-kernel Lean 4 formalization advancing the upper-bound and spectral theory of the **uniform
Littlewood constant** and **multiplicative Dirichlet spectrum** (Bandi–Fregoli–Kleinbock,
`arXiv:2504.02258`; Schleischitz, `arXiv:2603.12611v1`; Moshchevitin, `arXiv:2605.26188v1`;
Mirzadeh, `arXiv:2611.17189v1`).

## Mathematical Context

For `(x, y) ∈ ℝ²` and real scale `Q ≥ 1`, let `‖t‖ = min_{k ∈ ℤ} |t - k| = |t - round t|` denote
the distance to the nearest integer, and define the finite-scale uniform Littlewood functional,
uniform Littlewood constant, and **multiplicative Dirichlet spectrum** (`arXiv:2603.12611v1`,
Section 10.1, Problem 4) by

$$F_Q(x, y) := Q \min_{1 \le q \le \lfloor Q \rfloor} \|q x\| \cdot \|q y\|, \qquad L(x, y) := \limsup_{Q \to \infty} F_Q(x, y), \qquad \mathbb{S}_{\mathrm{UL}} := \{ L(x, y) : (x, y) \in \mathbb{R}^2 \}$$

(following Mirzadeh `arXiv:2611.17189v1`, eq. (1.2); Moshchevitin `arXiv:2605.26188v1` writes
`1 ≤ q < Q`, which agrees at every non-integer `Q` and defines the same asymptotic `limsup`).

While Bandi, Fregoli, and Kleinbock (`arXiv:2504.02258`, 2025) proved `L(x, y) = 0` for
Lebesgue-almost every `(x, y)`, Schleischitz (`arXiv:2603.12611v1`, March 2026) disproved the
uniform Littlewood conjecture (`sup L > 0.005326`) and posed **Problem 4** (Section 10.1):
determine `\mathbb{S}_{\mathrm{UL}}`, noting that only `|\mathbb{S}_{\mathrm{UL}}| ≥ 2`
(`{0} ⊊ \mathbb{S}_{\mathrm{UL}} ⊆ [0, 1 / 2]`) was rigorously known, suggesting that
`\mathbb{S}_{\mathrm{UL}}` contains some interval `[0, c]` (`0 < c ≤ 1 / 2`), and remarking that
his Theorem 2.1 indicated `\mathbb{S}_{\mathrm{UL}}` might be `[0, 1 / 2]`. Moshchevitin
(`arXiv:2605.26188v1`, May 2026, Theorem 1) used Fibonacci denominators to construct pairs with

$$L(x, y) \ge \frac{2}{3 + \sqrt{5}} = \frac{3 - \sqrt{5}}{2} \approx 0.38196601,$$

without proving exact attainment `L(x, y) = 2 / (3 + √5)` or interval containment in
`\mathbb{S}_{\mathrm{UL}}`. In the opposite direction, the only universal upper bound recorded in
the literature (Mirzadeh, `arXiv:2611.17189v1`, November 2026, eq. (1.9)) was the one-dimensional
Dirichlet estimate `L(x, y) ≤ 1 / 2`.

## Main Machine-Checked Results

1. **Exact `2 / 5` Global Finite-Scale Supremum (`Q ≥ 2`) and Universal Bound `L(x, y) ≤ 2 / 5`**
   (`SternBrocotAndExactTwoFifthsSupremum.lean`):
   * Constructs the scale-`N` Stern–Brocot Farey bracket `1 ≤ q₁ < q₂ ≤ N` (`N + 1 ≤ q₁ + q₂`,
     `q₂ α₁ + q₁ α₂ = 1`) and proves the determinantal harmonic and arithmetic-mean
     ray-elimination inequalities together with the torus triple sum inequality
     `‖u‖ + ‖v‖ + ‖u + v‖ ≤ 1` (`Definitions.lean`).
   * Combines two-pair (`2 q₁ ≤ N`) and three-pair (`2 q₁ ≥ N + 1`) lattice eliminations to prove
     that for **every** `Q ≥ 2` and **every** `(x, y) ∈ ℝ²`,
     $$F_Q(x, y) \le \frac{2}{5} \cdot \frac{Q}{\lfloor Q \rfloor + 1} < \frac{2}{5}$$
     (`uniformLittlewoodScale_le_two_fifths`, `uniformLittlewoodScale_lt_two_fifths`), with exact
     supremum `2 / 5` approached as `Q → 5⁻` at `(1 / 5, 2 / 5)`, yielding `L(x, y) ≤ 2 / 5` for
     all `(x, y) ∈ ℝ²` (`uniformLittlewoodConstant_le_two_fifths`).

2. **Conditional `2 / (3 + √5)` Upper Bound Under Divergent Convergent Ratios**
   (`OddFibonacciMinimaxAndGoldenRatioBound.lean`):
   * Establishes the odd-Fibonacci simultaneous minimax law (`oddFibMinimax_le`,
     `oddFibMinimax_attained`, `oddFib_ratio_bounds`) and Farey-bracket denominator localization,
     proving that whenever either `x` or `y` satisfies `HasDivergentConvergentRatios` (including
     every irrational whose continued-fraction partial quotients satisfy `a_n → ∞`),
     $$L(x, y) \le \frac{2}{3 + \sqrt{5}} = \frac{3 - \sqrt{5}}{2}$$
     (`uniformLittlewoodConstant_le_golden_of_divergent`).

3. **Golden-Ratio Continuum Interval in the Multiplicative Dirichlet Spectrum and Dense Continuum
   Exact Level Sets** (`FibonacciLatticeAndCoprimeSieve.lean`,
   `MultiplicativeDirichletSpectrum.lean`):
   * Proves via Cassini decomposition and d'Ocagne's identity that for every `n ≥ 2`,
     `1 ≤ k < F_{n + 1}`, and `m ∈ ℤ`, `min(k, F_{n + 1} - k) · |k F_n - m F_{n + 1}| ≥ F_{n - 1}`
     (`fib_linear_form_mul_ge`, `fib_symm_mul_ge`), yielding the exact finite-scale rational torus
     product identity
     $$\min_{1 \le q \le F_{2r + 1} - 1} \left\|q \frac{a}{F_{2r + 1}}\right\| \cdot \left\|q \frac{b}{F_{2r + 1}}\right\| = \frac{F_{2r - 1}}{F_{2r + 1}^2}$$
     whenever `\gcd(a, F_{2r + 1}) = 1` and `F_{2r} a ≡ b (mod F_{2r + 1})`
     (`uniformLittlewoodMinNat_fib_rational_eq`).
   * Combines the orthogonal rotated square Fibonacci lattice `F_{2r + 1} = F_r² + F_{r + 1}²`
     (`e₁ = (F_r, (-1)^{r + 1} F_{r + 1})`, `e₂ = (F_{r + 1}, (-1)^r F_r)`) with an
     inclusion-exclusion sublinear coprime shift (`16^{|S|} R³ ≤ 27⁴ Φ⁴`,
     `exists_coprime_shift_int`) to construct coprime Fibonacci lattice points inside any open
     rectangle `(u₁, u₂) × (v₁, v₂) ⊆ ℝ²` (`exists_coprime_fib_lattice_in_box`).
   * Uses Lipschitz window-maximum intermediate-value interpolation between coprime Fibonacci
     lattice rationals and high-denominator bridge rationals across a primitive-recursive binary
     Cantor tree to prove:
     $$\left[0,\; \frac{2}{3 + \sqrt{5}}\right] = \left[0,\; \frac{3 - \sqrt{5}}{2}\right] \subseteq \mathbb{S}_{\mathrm{UL}} \subseteq \left[0,\; \frac{2}{5}\right]$$
     (`Icc_golden_subset_multiplicativeDirichletSpectrum`,
     `multiplicativeDirichletSpectrum_golden_sandwich`), proving exact attainment
     `2 / (3 + √5) ∈ \mathbb{S}_{\mathrm{UL}}`
     (`goldenLittlewoodConstant_mem_multiplicativeDirichletSpectrum`), refuting Schleischitz's
     Problem 4 suggestion `\mathbb{S}_{\mathrm{UL}} = [0, 1 / 2]`
     (`half_notMem_multiplicativeDirichletSpectrum`), and embedding an injective Cantor set
     `f : (ℕ → Bool) → ℝ × ℝ` in every open rectangle `(a₁, b₁) × (a₂, b₂) ⊆ ℝ²` on which
     `L((f ω).1, (f ω).2) = c` and `LittlewoodPair (f ω).1 (f ω).2` hold simultaneously
     (`exists_cantor_embedding_exact_level_and_littlewood`,
     `schleischitz_problem4_continuum_interval_mathlib_primitives`).

## Module Layout

* `Definitions.lean` — nearest-integer metric `nearestIntDist`, torus triple sum inequality,
  classical `LittlewoodStatement`, and 2D uniform Littlewood functional and constant.
* `SternBrocotAndExactTwoFifthsSupremum.lean` — scale-`N` Stern–Brocot bracket, determinantal
  harmonic and AM ray-elimination, `2 / 5` finite-scale supremum (`Q ≥ 2`), and universal
  `L(x, y) ≤ 2 / 5` bound.
* `OddFibonacciMinimaxAndGoldenRatioBound.lean` — odd-Fibonacci minimax and small-bracket lemmas,
  and conditional `L(x, y) ≤ 2 / (3 + √5)` upper bound under divergent convergent ratios.
* `FibonacciLatticeAndCoprimeSieve.lean` — Cassini/d'Ocagne 1-step Fibonacci torus product law,
  inclusion-exclusion sublinear coprime shift, and rotated square Fibonacci lattice density.
* `MultiplicativeDirichletSpectrum.lean` — `multiplicativeDirichletSpectrum`, Lipschitz
  window-maximum IVT interpolation, Cantor level-set embedding with simultaneous `LittlewoodPair`,
  `[0, 2 / (3 + √5)] ⊆ 𝕊_UL ⊆ [0, 2 / 5]`, and Mathlib-primitive parity theorem.
* `Questions.lean` — `@[open_question, search_keys ...]` registrations of the three settled
  theorems and four open frontier questions.

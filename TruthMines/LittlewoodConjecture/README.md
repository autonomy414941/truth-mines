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

4. **Exact `5 / 13` Step-3 Global Finite-Scale Supremum (`Q ≥ 5`), Universal Bound
   `L(x, y) ≤ 5 / 13`, and `85.31%` Reduction of Schleischitz's Problem 4 Gap**
   (`Step3CertificateChecker.lean`, `Step3CertificateData.lean`,
   `OddFibonacciStep3AndSpectrumBound.lean`):
   * Combines closed-form algebraic reductions with pure-kernel `ChunkTree` determinantal harmonic
     and arithmetic-mean ray-elimination certificates across finite scales `5 ≤ N ≤ 27` (`207`
     active coprime Stern–Brocot pairs) and 3D normalized boxes `(θ, u₀, ε)` for all `N ≥ 28`
     (`1 ≤ a + b ≤ 27`, where `a, b` are the mediant numerators/denominators `aM + bM`, `aP + bP`
     in `check3DLeaf`, partitioned into four sub-regimes by `2 q₁ ≤ N` vs. `2 q₁ ≥ N + 1` and
     `10 N < 9 (q₁ + q₂)` vs. `9 (q₁ + q₂) ≤ 10 N`) to prove that for **every** `Q ≥ 5` and
     **every** `(x, y) ∈ ℝ²`,
     $$F_Q(x, y) \le \frac{5}{13} \cdot \frac{Q}{\lfloor Q \rfloor + 1} < \frac{5}{13}$$
     (`uniformLittlewoodMinNat_le_5_div_13`, `uniformLittlewoodScale_le_5_div_13`,
     `uniformLittlewoodScale_lt_5_div_13`), with exact attainment
     `F_Q(1 / 13, 5 / 13) = (5 / 169) Q → 5 / 13` as `Q → 13⁻` on `12 ≤ Q < 13`
     (`uniformLittlewoodScale_at_1_div_13_5_div_13`,
     `exists_uniformLittlewoodScale_gt_5_div_13_sub`), settling the odd-Fibonacci staircase
     conjecture for all `1 ≤ r ≤ 3` (`uniformLittlewoodFibonacciStaircase_le_3`).
   * Deduces the universal asymptotic upper bound `L(x, y) ≤ 5 / 13 ≈ 0.38461538 < 2 / 5` for all
     `(x, y) ∈ ℝ²` (`uniformLittlewoodConstant_le_5_div_13`), vanishing of superlevel sets
     `E_c = ∅` for `c > 5 / 13` and `A_Q(c) = ∅` for `Q ≥ 5`, `c ≥ 5 / 13`, and the sharpened
     multiplicative Dirichlet spectrum sandwich:
     $$\left[0,\; \frac{2}{3 + \sqrt{5}}\right] = \left[0,\; \frac{3 - \sqrt{5}}{2}\right] \subseteq \mathbb{S}_{\mathrm{UL}} \subseteq \left[0,\; \frac{5}{13}\right], \qquad \frac{2}{5} \notin \mathbb{S}_{\mathrm{UL}}$$
     (`multiplicativeDirichletSpectrum_subset_Icc_5_div_13`,
     `two_fifths_notMem_multiplicativeDirichletSpectrum`,
     `multiplicativeDirichletSpectrum_5_div_13_sandwich`,
     `schleischitz_problem4_step3_mathlib_primitives`), eliminating `(5 / 13, 2 / 5]` (length
     `1 / 65 ≈ 0.01538462` out of `2 / 5 - 2 / (3 + √5) ≈ 0.01803399`, i.e., `85.31%` of the
     remaining undetermined gap in Schleischitz's Problem 4).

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
* `Step3CertificateChecker.lean` — Mathlib-free `Init`-only `ChunkTree` structural verifier for the
  `5 ≤ N ≤ 27` 1D and `N ≥ 28` 3D step-3 (`5 / 13`) certificates.
* `Step3CertificateData.lean` — packed 512-bit `ChunkTree` witnesses verified in the pure Lean
  kernel (`by decide`, zero `native_decide`).
* `OddFibonacciStep3AndSpectrumBound.lean` — soundness of the step-3 verifiers, exact `5 / 13`
  supremum across `Q ≥ 5`, verification of steps `1 ≤ r ≤ 3` of the odd-Fibonacci staircase,
  universal `L(x, y) ≤ 5 / 13` bound, `[0, 2 / (3 + √5)] ⊆ 𝕊_UL ⊆ [0, 5 / 13]`, `2 / 5 ∉ 𝕊_UL`,
  and Mathlib-primitive parity theorem.
* `HomogeneousReductions.lean` — reduction of `LittlewoodStatement` to `Bad(ℝ)²` and to
  `ℚ`-linearly independent pairs (`littlewoodPair_of_rat_linear_dependent`,
  `littlewoodStatement_iff_hard_core`), independent `Aff₁(ℚ) × Aff₁(ℚ)` rational affine invariance,
  1D Dirichlet approximation, convergent/subsequence denominator criteria, and the universal
  Einsiedler–Katok–Lindenstrauss Proposition 11.1 positive diagonal `SL₃(ℝ) / SL₃(ℤ)` cone
  equivalence on all `(x, y) ∈ ℝ²`.
* `PellToralDynamics.lean` — explicit `Bad(ℝ)` membership (`1 / (2 √d + 1)`) for all quadratic
  surds `√d` (`¬ IsSquare d`), Pell unit towers `(P_k, Q_k)` and Chebyshev recurrences, invertible
  `GL₂(ℤ)` hyperbolic toral companion dynamics, and the rational point closure criterion for
  `(√d, β)` and `(√2, √3)`.
* `Rank2PellWindow.lean` — uniform Diophantine bounds on the 2D Pell window
  `q = |c₀ Q_k + c₁ Q_{k+1}|`, automatic divergence via `Bad(ℝ)`, 2D Dirichlet linear-form
  pigeonhole attainment of `O(1)` simultaneous thresholds, and the singular covector decay
  criterion for `(√d, β)` and `(√2, √3)`.
* `QuadraticNormObstruction.lean` — exact Binet and Galois-norm asymptotic identities
  `2 √d · q_k · (p_k - q_k √d) = (c₁² - d c₀²) - λ̄²ᵏ (c₁ - c₀ √d)²`, sequential compactness and
  forward toral invariance of Pell `ω`-limit sets on `[0, 1]²`, exact norm-weighted obstruction
  sets `QuadraticNormObstruction d ε₀`, infinite-rank commutative `ℤ[√d] \ {0}` toral endomorphism
  semigroup scaling, 1D rational subtorus / hyperplane annihilation, and topological total
  disconnectedness of any putative exception `(√d, β)` (including `(√2, √3)`).
* `DualPellAndIsolation.lean` — global uniform cubic-product gap on `Bad(ℝ)²`, symmetric diagonal
  null-sublattice escape `a(t, t) = diag(e⁻²ᵗ, eᵗ, eᵗ)`, uniform Mahler compactness systole bounds
  and limit-lattice null-plane elimination, and the non-abelian `SO(2, 1)(ℤ)` dual-Pell arithmetic
  stabilizer of `Q_{a,b}(q, p₁, p₂) = b p₁² + a p₂² - a b q²` together with strict `ℤ`- and
  `ℚ`-anisotropy of `Q_{2,3} = 3 p₁² + 2 p₂² - 6 q²`.
* `MultiplicativeDualTransference.lean` — universal pairwise multiplicative Perron–Khintchine dual
  transference (`littlewoodPair_iff_dualLittlewoodPair`, `littlewoodStatement_iff_dualLittlewood`)
  on all `(x, y) ∈ ℝ²` via finite geometry-of-numbers pigeonhole in both directions, explicit
  Liouville–Littlewood bounded-offset rigidity (`dual_inhomogeneous_offset_lower_bound_biquadratic`,
  `dual_inhomogeneous_offset_lower_bound_sqrt2_sqrt3`) forcing `|round(u_k √a + v_k √b)| → ∞`, and
  the exact purely integer-polynomial quartic Diophantine equivalence for biquadratic pairs
  (`littlewoodPair_biquadratic_iff_quartic_diophantine`) and `(√2, √3)`
  (`littlewoodPair_sqrt2_sqrt3_iff_quartic_diophantine`:
  `|(m² - 2 u² - 3 v²)² - 24 u² v²| < ε m` for `u, v, m ≥ 1`, `N ≤ max u v`).
* `PisotDigitAndTriplePell.lean` — greedy base-`λ` Pisot–Pell numeration (`T_λ(ρ) = λ ρ - min(D, ⌊λ ρ⌋₊)`),
  exact finite-`k` Binet telescoping `γ - (M_k(γ) - N_k(γ) √d) = λ̄ᵏ T_λᵏ(γ)`, scale-cancelling
  pairwise difference bound across multiples `{w β}`, unconditional weighted-gap, proximality, and
  zero-run criteria for `LittlewoodPair √d β` and `LittlewoodPair √2 √3` together with uniform
  `η₀ / |w₁ - w₂|` separation of all counterexamples, triple-Pell simultaneous quadratic-norm
  decomposition in `ℤ[√(a b)]`, `ℤ[√a]`, and `ℤ[√b]`, and exact `ℤ[√a, √b, √(a b)]×` unit-plane
  `√(a b)`-elimination (`D m₀ - C u₀ - B v₀ = 0`).
* `HardCoreBadCantorAndStabilizer.lean` — self-contained simple continued-fraction engine
  (`cfReal`, exact Möbius tail `cfReal_mobius`, sequence injectivity `cfReal_injective`,
  periodic evaluation `cfReal_const_two_mul`, and universal `Bad(ℝ)` theorem
  `isBadlyApproxReal_cfReal`), explicit injective Cantor continuum
  `hardCoreBadCantor a : (ℕ → Bool) ↪ ℝ` (`a ≥ 1`, `d = a² + 1`) inside `Bad(ℝ)` linearly
  independent of `{1, √d}` over `ℚ` with unconditional `LittlewoodPair (Real.sqrt d) (hardCoreBadCantor a ω)`
  (`hardCoreBadCantor_in_hard_core`, `littlewoodPair_sqrt2_hardCoreBadCantor`), and Schmidt
  norm-form subspace non-degeneracy (`biquadratic_subspace_stabilizer_iff`,
  `biquadratic_unit_stabilizer_eq_pm_one`) with 2D coordinate-plane Pell stabilizer dichotomy
  (`biquadratic_coord_planes_stabilized`).
* `QuadraticFieldCantorAndParryEntropy.lean` — unconditional Lagrange–Dirichlet–Brahmagupta
  Pell unit theorem (`exists_pell_unit`, `exists_pell_unit_nat`: `u² - d v² = 1` with
  `u ≥ 2, v ≥ 1` for every non-square `d`), universal 2-step continued-fraction Fibonacci
  doubling `cfDen_two_step_mul_two`, period-2 evaluation `cfReal_pellAltPQ`
  (`[0; 1, 2u - 2, 1, 2u - 2, …] = 1 - u + v √d`), universal real quadratic hard-core
  `Bad(ℝ)²` Cantor continuum resolution for every non-square `√d` (`exists_sqrt_hardCoreBadCantor`,
  `littlewoodPair_sqrt3_hardCoreBadCantor`) and every irrational root `α` of
  `A α² + B α + C = 0` (`isBadlyApproxReal_rat_affine`,
  `exists_quadratic_irrational_hardCoreBadCantor`), and exact uncapped Parry–Pisot
  β-transformation contraction on `[0, 1)` (`pellPisotRem_mem_Ico_one`,
  `pellPisotRem_same_word_sub_lt`) with uniform `⌊η₀ λ^L⌋₊ + 1 > η₀ λ^L` exponential cylinder
  occupation across all iterates `k ∈ ℕ` for any putative counterexample
  (`pisot_distinct_word_card_lower_bound_of_not_littlewoodPair`,
  `sqrt2_sqrt3_parry_cylinder_growth_of_not_littlewoodPair`).
* `ContinuedFractionBadCharacterizationAndPrimalPell.lean` — converse convergent upper bound
  `cfDen_mul_nearestIntDist_lt_inv_pq` (`q_n ‖q_n · cfReal b‖ < 1 / b_n`), Gauss simple
  continued-fraction completeness `cfReal_gaussPQ_eq` on `ℝ \ ℚ`, complete classical
  continued-fraction characterization of `Bad(ℝ)` (`isBadlyApproxReal_iff_bounded_gaussPQ`,
  `littlewoodPair_of_unbounded_gaussPQ_left`) and symbolic bounded-PQ equivalence for the 1930
  conjecture (`littlewoodStatement_iff_bounded_cfReal`), Legendre's 1798 convergent recognition
  theorem (`exists_cf_convergent_of_lt_inv_two_mul`, `coprime_eq_cfNum_cfDen_of_lt_inv_two_mul`),
  and the primal split-Pell quartic Diophantine equivalence for `(√a, √b)` and `(√2, √3)`
  (`littlewoodPair_sqrt_iff_primal_pell_product`,
  `littlewoodPair_sqrt2_sqrt3_iff_primal_pell_product`,
  `primal_pell_factors_pos_and_min_lt_sqrt`).
* `CubicFieldResolutionAndRotation.lean` — trigonometry-free aperiodic `SO(2, ℝ)` linear-form
  crossing theorem (`exists_so2Iter_linear_form_lt` via finite box pigeonhole and `det(I - P)`
  geometric-sum inversion), real cube roots and `ℚ`-linear independence of
  `{1, ∛(m³ + 1), ∛(m³ + 1)²}` (`cubic_rat_linear_independent`,
  `cbrt_succ_cube_rat_linear_independent`), and unconditional resolution of `LittlewoodPair` on
  every pure cubic field `ℚ(∛(m³ + 1))` (`m ≥ 1`, `littlewoodPair_pure_cubic_field`,
  `littlewoodPair_cbrt_succ_cube`), including `(∛2, ∛4)` and all `(α, β) ∈ ℚ(∛2)²`
  (`littlewoodPair_cbrt2_cbrt4`, `littlewoodPair_rat_cbrt2_field`).
* `TotallyRealCubicPeckAndTangentConic.lean` — unconditional quantitative Peck `O(1 / log q)`
  logarithmic bound (`peck_logarithmic_bound_shanks_cubic_field`) and `LittlewoodPair` resolution
  (`littlewoodPair_shanks_cubic_field`) across all Shanks simplest totally real cyclic cubic
  fields `ℚ(θ_a)` (`X³ - a X² - (a + 3) X - 1 = 0`, `a ≥ -1`, including the minimal-discriminant
  `Δ = 49` field `ℚ(2 cos(2π/7))` `littlewoodPair_minimal_totally_real_cubic_disc49` and `Δ = 81`
  field `ℚ(2 cos(2π/9))` `littlewoodPair_totally_real_cubic_disc81`) via 2-adic `ℚ`-irreducibility,
  conjugate-magnitude logarithmic unit independence (`shanks_pow_add_one_ne_pow`), homogeneous
  rank-2 Dirichlet unit balancing, and Hilbert-90 Galois-difference cancellation, paired with the
  biquadratic tangent-conic square-norm collapse (`biquadraticNorm_tangent_conic_eq_sq`,
  `biquadraticNorm_disc_conic_eq_sq`, `littlewoodPair_sqrt_of_disc_tangent_conic`), 3-adic
  Hasse–Minkowski `D = 1` obstruction (`two_sq_add_three_sq_eq_sq_iff_zero`), and minimal `D = 5`
  anti-correlated primal split-Pell pencil (`disc5_unit_slice_anticorrelated_pell`) for `(√2, √3)`.
* `BiquadraticNormBarrierAndNonGaloisCubicPeck.lean` — structural degree-3 vs. degree-4 biquadratic
  gap analysis and non-Galois `S_3` cubic Peck resolution: proves 4-element `ℚ`-linear independence
  of `{1, √a, √b, √(a b)}` (`biquadratic_four_rat_linear_independent`), exact Heron-triangle norm
  factorization (`biquadraticNormFull_heron_error_eq`), unconditional 3D simultaneous repulsion
  `1 ≤ 189 (a b)⁴ q max(‖q √a‖, ‖q √b‖, ‖q √(a b)‖)³` (`biquadratic_triple_repulsion_lower_bound`,
  forcing `244944 q ‖q √6‖³ ≥ 1` whenever `(√2, √3)` are simultaneously close in
  `sqrt2_sqrt3_sqrt6_repulsion_and_forcing`), bounded-norm expulsion from the `√(a b)`-free plane
  (`bounded_norm_forces_sqrt_ab_nonzero`), and the degree-4 exponential relative-cancellation
  barrier (`biquadratic_exponential_conjugate_cancellation_barrier`: bounded-norm unit cosets in
  `ℤ[√2, √3]` require `O(q⁻¹/⁶) = O(e⁻⁽¹/⁶⁾ ˡᵒᵍ ᵍ)` conjugate cancellation vs. `O(1 / log q)` in
  degree 3), together with an unconditional quantitative `O(1 / log q)` Peck theorem across all
  non-Galois `S_3` totally real cubic fields `ℚ(θ_a)` (`X³ - a² X + 1 = 0`, `a ≥ 2`, non-square
  discriminant `4 a⁶ - 27` via `not_isSquare_s3_cubic_disc`, Cayley–Hamilton derivative-adjugate
  multiplier `s3EulerAdjugate`, degree-6 splitting-ring log-unit independence `s3LogUV_pos_and_indep`,
  `peck_logarithmic_bound_non_galois_s3_cubic_field`, `littlewoodPair_non_galois_s3_cubic_field`,
  and minimal prime-discriminant `Δ = 229` resolution `littlewoodPair_minimal_prime_disc229_s3_cubic`).
* `BiquadraticDoublePeckAndBadConvergentHyperplane.lean` — Walsh–Hadamard double-cancellation
  `O(1 / log q)` biquadratic theorem and universal non-periodic Gauss-convergent rational hyperplane
  annihilation on `Bad(ℝ)²`: classifies all leading-cancellation multipliers in `ℚ(√a, √b)`
  (`biquadratic_walsh_hadamard_multiplier_classification`: simultaneous `(√a, √b)` cancellation
  holds iff `ν = m₃ √(a b)`, and simultaneous triple cancellation holds iff `ν = 0`), combines
  scale-forcing 2D Dirichlet balancing (`exists_dirichlet_2d_pos_linear_diff_lt_large`) with
  Lagrange's rank-3 Pell unit tower and Klein-four `ν = √a` double cancellation to prove
  `q · ‖q √a‖ · ‖q √b‖ · ‖q √(a b)‖ ≤ C / log q` across all biquadratic surd triples
  (`biquadratic_double_peck_logarithmic_bound`, `sqrt2_sqrt3_sqrt6_double_peck_logarithmic_bound`,
  `littlewoodTriple_biquadratic_surds`, `littlewoodTriple_sqrt2_sqrt3_sqrt6`, squaring generic
  degree-4 Peck's `O((log q)⁻¹/²)` decay rate to `O(1 / log q)`), and proves without periodicity
  that for every irrational `α ∈ ℝ \ ℚ` rational cluster points of `{Q_m(α) β mod 1}` imply
  `LittlewoodPair α β` (`littlewoodPair_of_gauss_convergent_rat_cluster`) with Roth-type cubic
  repulsion `|θ - r| ≥ η₀ / r.den³` for any putative counterexample
  (`gauss_convergent_cluster_cubic_irrationality`), while for every `α ∈ Bad(ℝ)` every 2D
  convergent window `|c₀ Q_m(α) + c₁ Q_{m+1}(α)|` diverges linearly (`bad_convergent_window_bounds`),
  annihilates every rational affine hyperplane `c₀ u + c₁ v ≡ r (mod 1)`
  (`littlewoodPair_of_bad_convergent_rat_hyperplane`), and enforces exponential multi-step
  Ostrowski gap repulsion `‖(Q_{m+k}(α) - Q_m(α)) β‖ ≥ η₀ / (1 + (M_α + 1)^k)`
  (`bad_convergent_gap_difference_repulsion`).
* `WeylChamberMahlerAndZeckendorfBadEntropy.lean` — complete 2D positive Weyl-chamber Mahler
  systole equivalence on all of `ℝ²` and universal non-periodic Zeckendorf–Ostrowski Fibonaccian
  box-entropy on `Bad(ℝ)²`: proves exact 3-coordinate Cartan equipartition and cube-norm identity
  `‖sl3DiagAct t₁ t₂ (u_{x,y}(q, round(q x), round(q y)))‖_∞³ = q ‖q x‖ ‖q y‖` without `Real.rpow`
  (`weyl_chamber_exact_balancing_point`), establishes the bidirectional 2D Weyl-chamber Mahler
  systole equivalence `¬ LittlewoodPair x y ↔ ∃ σ > 0, ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ∀ (q, p₁, p₂) ≠ 0,
  σ ≤ ‖sl3DiagAct t₁ t₂ (u_{x,y}(q, p₁, p₂))‖_∞³` across all `(x, y) ∈ ℝ²`
  (`not_littlewoodPair_iff_weyl_chamber_mahler_systole`,
  `littlewoodStatement_iff_no_weyl_chamber_mahler_systole`), proves uniform finite-denominator
  escape `Q_max < q.natAbs` in the interior Weyl cone
  (`weyl_chamber_interior_finite_denominator_escape`) and logarithmic Cartan wall localization of
  Gauss convergents (`weyl_chamber_gauss_convergent_wall_localization`), and constructs the exact
  `Nat.fib (L + 2)`-element non-adjacent MSB Zeckendorf–Ostrowski word family (`zeckendorfWords`,
  `zeckendorfMSBConvSum`) proving that every putative counterexample `(α, β)` with `α ∈ Bad(ℝ)`
  (`gaussPQ(fract α)_n ≤ M_α`) occupies at least `Nat.fib (L + 2)` distinct intervals of width
  `η₀ / (L (M_α + 1)^{L+1})` in `[0, 1)` at every scale `m ≥ N₀` and length `L ≥ 1`
  (`zeckendorf_bad_phase_separation`, `zeckendorf_bad_fibonacci_box_occupation`,
  `gaussPQ_fract_sqrt_sq_add_one`, `sqrt2_sqrt3_zeckendorf_fibonacci_box_occupation`).
* `SplitPellPencilNormQuarticAndDualOstrowskiValuation.lean` — complete split-Pell pencil
  stereographic norm-quartic classification and universal dual Ostrowski trailing-zero valuation
  equivalence: classifies every conic `A (p₁² - a q²) + B (p₂² - b q²) = 0` (`A = b q₀² - v₀²`,
  `B = u₀² - a q₀²`, `C = b u₀² - a v₀²`, `q₀ ≠ 0`) via quadratic stereographic parameterization
  whose Pell defects collapse simultaneously to the `√(a b)`-free biquadratic norm binary quartic
  form `F(s, t) = biquadraticNormFull a b (v₀ s - u₀ t, q₀ t, -q₀ s, 0)` with
  `(p₁² - a q²)(p₂² - b q²) = -A B · F(s, t)²`
  (`splitPellConic_defects_eq_biquadraticNormFull`), proves strict integer anisotropy `|F(s, t)| ≥ 1`
  (`splitPellNormQuartic_ne_zero_and_one_le_abs`), 100% projective rational surjectivity in coprime
  parameters `Int.gcd s t = 1` (`splitPellConic_projective_surjective`), `3 × 3` Cramer–Bézout GCD
  divisibility `g ∣ 4 q₀³ A B C` (`splitPellConic_gcd_dvd_discriminant`), and the single-conic
  cubic super-Liouville barrier (`splitPellConic_super_liouville_cubic_barrier`,
  `sqrt2_sqrt3_pencil_conic_escape_of_subcubic_irrationality`), paired with the canonical greedy
  Ostrowski numeration system (`ostrowskiDigit_spec`, `ostrowskiValSeq_spec`,
  `ostrowskiValSeq_cfDen`), the universal two-sided Ostrowski sandwich
  `1 / Q_{v_α(q)+3}(α) < ‖q α‖ < 1 / Q_{v_α(q)}(α)` on all `α ∈ ℝ \ ℚ`
  (`ostrowski_cfReal_sandwich`, `ostrowski_nearestIntDist_sandwich`), the bidirectional combinatorial
  `Bad(ℝ)²` equivalence `LittlewoodPair α β ↔ liminf q / (Q_{v_α(q)}(α) Q_{v_β(q)}(β)) = 0`
  (`dual_ostrowski_product_sandwich`, `littlewoodPair_bad_iff_dual_ostrowski_valuation`,
  `littlewoodPair_sqrt2_sqrt3_iff_dual_ostrowski_valuation`), and unconditional cross-convergent
  valuation forcing (`littlewoodPair_of_unbounded_cross_convergent_ostrowskiVal`,
  `cross_convergent_ostrowskiVal_bounded_of_not_littlewoodPair`).
* `OstrowskiFullDimensionAndSuffixMeasure.lean` — full box-dimension `= 1` Ostrowski suffix torus
  packing, uniform positive measure `≥ η₀ / 2`, and dual suffix disjointness: proves for every
  partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, zero `Bad(ℝ)` hypothesis) and `1 ≤ u ≤ U`
  the exact continuant recurrence (`ostrowskiSuffixFinset_card_base`,
  `ostrowskiSuffixFinset_card_rec`), universal constant-factor cardinality sandwich
  `Q_{U+1} ≤ Q_u · card(u, U) ≤ 2 · Q_{U+1}` (`ostrowskiSuffixFinset_card_sandwich`), and sharp
  pairwise gap `Q_{u-1} ≤ q₁ - q₂` (`ostrowskiSuffixFinset_min_gap`), combines them with the
  scale-free `2 / Q_u(α)` difference bound (`ostrowskiSuffix_diff_nearestIntDist_lt`) to prove that
  for **every** irrational `α ∈ ℝ \ ℚ`, **every** `β ∈ ℝ`, and any uniform lower bound
  `∀ q ≥ N₀, η₀ ≤ q ‖q α‖ ‖q β‖` (`η₀ > 0`), all `N = card(u, U)` suffix phases `{q β mod 1}` at
  every `u ≥ N₀ + 3` and `U ≥ u` have `Θ(1 / N)` Delone separation
  `‖(q₁ - q₂) β‖ > η₀ Q_u(α) / (2 Q_{U+1}(α))` (`ostrowski_suffix_delone_separation`), occupy `N`
  distinct intervals of width `δ = η₀ Q_u(α) / (2 Q_{U+1}(α))` covering uniform positive Lebesgue
  measure `η₀ / 2 ≤ N · δ ≤ 1 + δ` (`ostrowski_suffix_positive_measure_box_occupation`,
  `sqrt2_sqrt3_ostrowski_positive_measure_occupation`, forcing `η₀ ≤ 2` and upgrading Phase 15's
  Fibonaccian entropy to full box-counting dimension `= 1`), and establishes dual suffix
  disjointness on `[max N₀ 1, X]` (`dual_ostrowski_suffix_disjoint_on_interval`) plus cross-base
  valuation capping (`ostrowski_suffix_cross_valuation_cap`).
* `OstrowskiDeloneEquivalenceAndSumsetFactorization.lean` — bidirectional Ostrowski–Delone
  minimum-spacing equivalence and 1-digit buffered multi-block sumset factorization: proves for
  every irrational `α ∈ ℝ \ ℚ` and `β ∈ ℝ` that Delone minimum-spacing collapse
  `‖(q₁ - q₂ : ℤ) β‖ < c / S(u, U).card` on `ostrowskiSuffixFinset (gaussPQ (fract α)) u U` at
  arbitrarily large `u` unconditionally implies `LittlewoodPair α β`
  (`littlewoodPair_of_ostrowski_delone_collapse`), upgrades this to a complete bidirectional
  equivalence across all `α ∈ Bad(ℝ)` and `β ∈ ℝ`
  (`littlewoodPair_iff_ostrowski_delone_collapse_of_isBadlyApproxReal`,
  `littlewoodPair_sqrt2_sqrt3_iff_ostrowski_delone_collapse`,
  `littlewoodStatement_iff_ostrowski_delone_collapse`), and proves that inserting a single zero
  Ostrowski digit (`c_{k+1} = 0`) yields exact coordinatewise digit additivity
  `ostrowskiDigit b (q' + r) m = ostrowskiDigit b q' m + ostrowskiDigit b r m`
  (`ostrowskiSuffix_buffered_digit_add`), direct-sum injectivity and sumset inclusion
  (`ostrowskiSuffix_buffered_sumset_inj_and_subset`), and arbitrary `(R + 1)`-block Minkowski
  sumset embedding (`ostrowskiSuffix_multiblock_sum_mem_and_injective`).
* `CauchyDavenportOstrowskiCoveringAndInhomogeneous.lean` — iterated Cauchy–Davenport Ostrowski
  suffix circle covering and quantitative Bertrand-postulate inhomogeneous twists: proves
  `(R + 1)`-fold Minkowski sumset surjectivity on `ZMod p`
  (`zmod_iterated_cauchy_davenport`, `zmod_iterated_cauchy_davenport_surjective`), proves for every
  irrational `α ∈ ℝ \ ℚ` (zero `Bad(ℝ)` hypothesis) and `β ∈ ℝ` under `q ‖q α‖ ‖q β‖ ≥ η₀ > 0`
  that every Ostrowski suffix block `S(u, U)` with `6 p · Q_u(α) ≤ Q_{U+1}(α)` hits at least
  `(3 η₀ / 8) p` distinct residue bins `⌊p · fract(q β)⌋₊ ∈ ZMod p`
  (`ostrowski_suffix_zmod_residue_card_lower_bound`), combines `R + 1 = ⌊4 / η₀⌋₊ + 1` buffered
  blocks to prove universal circle everywhere-denseness of `{q β mod 1 : u₀ ≤ v_α(q)}` on
  `(ℝ \ ℚ) × ℝ` and its contrapositive phase-omission Littlewood criterion
  (`ostrowskiSuffix_multiblock_prime_circle_covering`,
  `ostrowskiSuffix_everywhere_dense_circle_of_not_littlewoodPair`,
  `littlewoodPair_of_ostrowskiSuffix_phase_omission`), and pairs Bertrand's postulate
  (`n < p ≤ 2 n`) with minimal continued-fraction scale selection on `Bad(ℝ)` and `(√2, √3)` to
  establish explicit polynomial-scale inhomogeneous recurrence
  `q < (108 (M + 1)² (R + 1) / ε)^{R + 1} · Q_{u₀}(α)` and
  `q · ‖q α‖ · ‖q β - γ‖^{R + 1} < (108 (M + 1)² (R + 1))^{R + 1}` uniformly across all `γ ∈ ℝ`
  (`bad_polynomial_inhomogeneous_ostrowski_covering`,
  `sqrt2_sqrt3_polynomial_inhomogeneous_ostrowski_covering`).
* `HyperbolicPellInhomogeneousEquivalenceAndCrossTwist.lean` — `SL₂(ℤ)` hyperbolic
  Pell–inhomogeneous duality, three-way equivalence, and weighted cross-twist forcing: proves the
  exact forward and inverse `SL₂(ℤ)` hyperbolic Binet identities and shifted Pell norm invariance
  `d (Q_k β - R₁)² - (P_k β - R₂)² = d M² - (K + β)²`
  (`pell_hyperbolic_forward_binet_and_norm`, `pell_hyperbolic_inverse_binet_and_norm`), establishes
  log-free integer-free hyperbolic Pell balancing (`pell_hyperbolic_balancing_step`) showing that
  1D twisted inhomogeneous decay `liminf_{|M| → ∞} |M| · ‖M √d - β‖ = 0` (`TwistedInhomogeneousDecay d β`)
  unconditionally forces both 2D Pell toral origin clustering
  `liminf_{k → ∞} max(‖Q_k β‖, ‖P_k β‖) = 0` (`PellToralOriginCluster d u v β`) and
  `LittlewoodPair √d β` (`pellToralOriginCluster_and_littlewoodPair_of_twistedInhomogeneousDecay`),
  completes the full bidirectional three-way equivalence
  `PellToralOriginCluster d u v β ↔ TwistedInhomogeneousDecay d β ↔ ShiftedPellNormCollapse d β`
  for every `β ∉ ℤ[√d]` (`pellToralOriginCluster_iff_twistedInhomogeneousDecay`,
  `twistedInhomogeneousDecay_iff_shiftedPellNormCollapse`,
  `biquadratic_pell_inhomogeneous_three_way_equivalence`,
  `sqrt2_sqrt3_pell_inhomogeneous_three_way_equivalence`), and derives the multi-denominator
  weighted linear-form criterion `n⁴ m · min(‖m √d - n β‖, ‖m √d + n β‖) → 0 ⟹ LittlewoodPair √d β`
  with symmetric `(√2, √3)` cross-twist forcing
  (`littlewoodPair_sqrt_of_weighted_linear_form_decay`,
  `littlewoodPair_sqrt2_sqrt3_of_weighted_linear_form_decay`).
* `InhomogeneousOstrowskiZeroRunsAndDualPrefixMixing.lean` — alternating inhomogeneous
  Ostrowski–Descombes zero-run equivalence, four-way `(√2, √3)` duality, and universal dual prefix
  mixing: constructs for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, zero
  `Bad(ℝ)` hypothesis) and **every** `β ∈ ℝ` the canonical alternating inhomogeneous Ostrowski digit
  stream `inhomOstrowskiDigit b β m` (`inhomOstrowskiDigit_spec`,
  `inhomOstrowskiConv_ostrowskiDigit_eq`, `inhomOstrowski_approx_of_zero_run`), proves zero-carryover
  cylinder interior stability (`inhomOstrowskiDigit_match_and_zero_run_of_approx`,
  `inhomOstrowskiDigit_mul_cfReal`, `ostrowskiDigit_prefix_of_approx`), establishes the
  unconditional `Bad(ℝ)` equivalence
  `TwistedInhomogeneousDecayReal α β ↔ HasUnboundedInhomOstrowskiZeroRuns α β ∨ HasUnboundedInhomOstrowskiZeroRuns α (-β)`
  across all `α ∈ Bad(ℝ)` and `β ∈ ℝ` (`bad_twisted_inhomogeneous_iff_signed_ostrowski_zero_runs`,
  `twistedInhomogeneousDecay_iff_signed_ostrowski_zero_runs`) together with the complete four-way
  `(√2, √3)` base-`(1 + √2)` Ostrowski–Pell equivalence and four-expansion syndeticity under
  `¬ LittlewoodPair √2 √3` (`sqrt2_sqrt3_four_way_ostrowski_pell_equivalence`,
  `sqrt2_sqrt3_syndetic_ostrowski_digits_of_not_littlewoodPair`), and couples zero-carryover
  cylinder stability with Phase 18's 1-digit buffered addition and Phase 19's multi-block covering
  to prove 100% joint surjectivity of arbitrary dual Ostrowski prefix pairs on `(ℝ \ ℚ)²` under
  `¬ LittlewoodPair α β` plus its forbidden-prefix criterion and explicit polynomial height bounds
  on `Bad(ℝ)` and `(√2, √3)` (`dual_ostrowski_joint_prefix_surjective_of_not_littlewoodPair`,
  `littlewoodPair_of_dual_ostrowski_forbidden_joint_prefix`,
  `bad_dual_ostrowski_polynomial_joint_prefix_bound`,
  `sqrt2_sqrt3_dual_ostrowski_polynomial_joint_prefix_bound`).
* `NonPeriodicGaussWindowAndBiquadraticFieldOstrowski.lean` — non-periodic `SL₂(ℤ)`
  Gauss-window inhomogeneous equivalence across all `Bad(ℝ)`, degree-4 biquadratic field-wide
  Ostrowski zero-run forcing on `ℚ(√a, √b)`, and universal asymmetric dual Ostrowski valuation
  splitting: eliminates quadratic-field / Pell periodicity completely by proving the exact forward
  and inverse `SL₂(ℤ)` Gauss-convergent inhomogeneous determinant identities for **arbitrary**
  partial-quotient sequences `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, including the `Bad(ℝ)`-free product bound
  `|M_k| · ‖M_k θ - β‖ ≤ 4 max(|e₀|, |e₁|)²`) together with non-periodic continued-fraction scale
  balancing on `Bad(ℝ)` (`gauss_convergent_forward_inhomogeneous_identity`,
  `gauss_convergent_inverse_inhomogeneous_identity`, `gauss_convergent_balancing_step`), establishes
  the full three-way non-periodic equivalence
  `GaussWindowOriginCluster α β ↔ TwistedInhomogeneousDecayReal α β ↔ (HasUnboundedInhomOstrowskiZeroRuns α β ∨ HasUnboundedInhomOstrowskiZeroRuns α (-β))`
  and rational-affine zero-run forcing across all `α ∈ Bad(ℝ)` and `β ∉ ℤα + ℤ`
  (`twistedInhomogeneousDecayReal_of_gaussWindowOriginCluster`,
  `bad_gaussWindow_and_littlewoodPair_of_twistedInhomogeneousDecayReal`,
  `bad_gaussWindow_inhomogeneous_ostrowski_three_way_equivalence`,
  `littlewoodPair_bad_of_rat_affine_ostrowski_zero_runs`), proves quadratic-field self-badness
  `ℚ(√d) ⊆ Bad_{√d}` (`not_twistedInhomogeneousDecay_of_mem_quadratic_field`) while lifting
  twisted inhomogeneous decay and base-`√a`/`√b` Ostrowski zero-run forcing to **every** degree-4
  field element `γ ∈ ℚ(√a, √b)` so that `¬ LittlewoodPair √2 √3 ⟹ ℚ(√2, √3) ⊆ Bad_{√2} ∩ Bad_{√3}`
  (`littlewoodPair_biquadratic_of_field_element_twisted_decay`,
  `littlewoodPair_biquadratic_of_field_element_ostrowski_zero_runs`,
  `sqrt2_sqrt3_biquadratic_field_badness_of_not_littlewoodPair`), and proves universal asymmetric
  dual Ostrowski valuation splitting `Q_{U+1}(α) < Q_u(α) · Q_{v_β(q)+3}(β) ≤ Q_{v_α(q)+4}(α) · Q_{v_β(q)+3}(β)`
  with `q ‖q α‖ ‖q β‖ < 2` across **all** irrational pairs `(α, β) ∈ (ℝ \ ℚ)²`
  (`universal_asymmetric_dual_ostrowski_valuation_exceeds_q`).
* `TwoSidedOstrowskiNaturalExtensionAndGreensKernel.lean` — exact two-sided Ostrowski
  natural-extension matrix, universal `Bad(ℝ)`-free midpoint zero-run forcing & quadratic bilinear
  lifting on `ℚ(α) + ℚ(α)β`, symmetric Ostrowski Green's-kernel convolution, and quantitative
  multiplicative pigeonhole (`p · β`) infinite zero-run forcing: proves the fundamental determinant
  identity `Q_{N+1} D_N + Q_N D_{N+1} = 1` (`cfDen_cfAbsErr_fundamental_det`), the exact two-sided
  past/future decomposition `(Q_N : ℝ) * β - R_N(β) = (-1)^N (q_N(β) D_N + Q_N z_N(β))` and `2 × 2`
  inverse reconstruction of `(q_N(β), z_N(β))` (`inhomOstrowski_twoSided_convergent_identity`),
  together with zero past/future cancellation at nonzero digits and 1D single-convergent zero-digit
  forcing `‖Q_N β‖ ≤ 1 / (B + 1)³ ⟹ d_{N-1}(β) = 0 ∨ d_N(β) = 0`
  (`inhomOstrowskiTwoSidedErr_sandwich_and_digit_forcing`); eliminates the `α ∈ Bad(ℝ)` and
  `d_{m-1} ≠ 0` hypotheses completely via midpoint screening (`universal_midpoint_twoSided_convergent_bound`,
  `gaussWindow_and_littlewoodPair_of_arbitrarily_long_ostrowski_zero_runs`), lifting zero-run
  forcing across every rational-linear plane `r₀ + r₁ α + r₂ β` (`r₂ ≠ 0`) on `(ℝ \ ℚ) × ℝ` with
  universal `ℝ²` dual digit syndeticity under `¬ LittlewoodPair α β`
  (`littlewoodPair_universal_of_rat_linear_ostrowski_zero_runs`,
  `universal_syndetic_ostrowski_digits_of_not_littlewoodPair`) and across the 4D bilinear space
  `ℚ(α) + ℚ(α)β` for every quadratic irrational `α` and arbitrary real `β ∈ ℝ`
  (`littlewoodPair_quadratic_bilinear_of_ostrowski_zero_runs`); establishes the exact symmetric
  Ostrowski Green's-kernel bilinear identity `K_b(j, k) = (-1)^{max(j,k)} Q_{min(j,k)} D_{max(j,k)}`,
  exponential finite-window boundary screening `< 2 / 2^{⌊L/2⌋}`, entire Ostrowski suffix cloud
  collapse on zero windows, and the closed-form metallic / base-`(1 + √2)` Toeplitz + rank-1 Hankel
  convolution for `(√2, √3)` (`ostrowskiGreensKernel_symm`, `ostrowski_greens_kernel_word_identity`,
  `ostrowski_greens_kernel_exact_identity`, `ostrowski_greens_kernel_window_screening`,
  `ostrowski_suffix_cloud_collapse_of_zero_window`, `metallic_ostrowski_greens_kernel_closed_form`,
  `sqrt2_sqrt3_ostrowski_toeplitz_convolution_approx`); and proves the scale-`N` two-sided window
  converse (`twoSided_zero_run_of_small_convergent_window`) plus 2D torus Dirichlet + infinite
  pigeonhole forcing of a single fixed multiplier `1 ≤ p ≤ 16 (B + 1)^{2 L + 2}` (`16 · 9^{L + 1}`
  for `(√2, √3)`) for which `±p β` exhibits **infinitely many** two-sided zero runs of length `2 L`
  (`dirichlet_2d_torus_simultaneous_approx`,
  `bad_multiplicative_pigeonhole_infinite_twoSided_zero_runs`,
  `sqrt2_sqrt3_multiplicative_pigeonhole_infinite_twoSided_zero_runs`).
* `SturmLiouvilleGreensOperatorAndCarryAutomaton.lean` — Sturm–Liouville continuant operator
  inversion of the Ostrowski Green's kernel, bounded-state multiplicative carry automata, sharp
  `Θ(log P)` zero-run asymptotics, and exponential coprime mutual exclusion: proves that the
  three-term continuant difference operator `(Δ_b f)(j) = f(j + 1) - b_j f(j) - f(j - 1)` (`j ≥ 1`)
  inverts `ostrowskiGreensKernel b j k` to the exact Kronecker delta `(-1)^{j+1} δ_{j,k}`
  (`ostrowskiGreensKernel_sturm_liouville_fundamental_solution`) and yields both the telescoped
  closed form of `V_j(β; u, U)` and exact integer digit recovery `(Δ_b V)(j) = (-1)^{j+1} d_j(β)`
  (`ostrowskiGreensPotential_closed_form_and_laplacian`); constructs the bounded-state integer carry
  automata `τ_N(p, β) = p E_N(β) - E_N(p β)` and `σ_N(p, β) = p E_N(β) + E_N(-p β)` in `[-p, p]`
  (and `[-(p + 1)/2, p]` of width `< 2 p` whenever `∀ n, 2 ≤ b n`, such as `√2`) satisfying the
  exact tridiagonal carry-digit laws `p d_N(β) - d_N(p β) = τ_{N+1} + b_N τ_N - τ_{N-1}` and
  `p d_N(β) + d_N(-p β) = σ_{N+1} + b_N σ_N - σ_{N-1}`, forcing `≤ 2` admissible next digits per
  step (`entropy ≤ log 2 < log(1 + √2)`) across every zero run of `±p β`
  (`ostrowskiMulCarry_exact_automaton`, `ostrowskiNegMulCarry_exact_automaton`,
  `zero_run_forces_tridiagonal_carry_representation_and_two_choice_branching`); proves the
  `Bad(ℝ)`-free single-multiplier bound `q ‖q α‖ ‖q β‖ < 2 p² / 2^{⌊L/2⌋}` and matching logarithmic
  upper ceiling `2^{⌊L/2⌋} < 2 p² / η₀` establishing the sharp `Θ(log P)` worst-case zero-run
  growth law on `(√2, √3)` (`universal_single_multiplier_zero_run_product_bound`,
  `universal_logarithmic_zero_run_ceiling_of_lower_bound`,
  `sqrt2_sqrt3_sharp_theta_log_zero_run_sandwich`); and combines sharp bounded Bézout coefficients
  `|u₁| + |u₂| ≤ (p₁ + p₂) / gcd(p₁, p₂)` (`bezout_bounded_int_coeffs`) to prove the two-multiplier
  GCD coincidence collapse `< 2 gcd(p₁, p₂) (p₁ + p₂) / 2^{⌊L/2⌋}`, `o(2^{L/2})` coprime zero-run
  coincidence forcing of `LittlewoodPair α β`, and mutual exclusion across all coprime pairs /
  distinct primes up to `(η₀ / 4) 2^{⌊L/2⌋}` (`universal_gcd_zero_run_coincidence_bound`,
  `littlewoodPair_of_exponential_coprime_zero_run_coincidences`,
  `coprime_zero_run_mutual_exclusion_of_lower_bound`).
* `GaussOstrowskiRenormalizationAndTailCoalescence.lean` — Gauss-shift multiplicative cocycle,
  exact even-step inhomogeneous Ostrowski digit renormalization, homoclinic `ℤα + ℤ`-coset tail
  coalescence, `(3 + 2√2)^s` Pell-unit digit-shift conjugacy for `√2`, and the 4-state binary
  addition carry automaton: proves the `Bad(ℝ)`-free multiplicative cocycle
  `cfAbsErr b (r + m) = cfAbsErr b (r - 1) * cfAbsErr (cfShift b r) m` (`cfAbsErr_gauss_shift_cocycle`)
  and exact even-step digit shift `d_m^{(T^{2s} b)}(z_{2s}(β)/D_{2s-1}) = d_{2s + m}^{(b)}(β)`
  whenever `d_{2s - 1}(β) ≠ 0` (`inhomOstrowski_even_shift_renormalization`); proves exact
  `ℤ`-shift digit invariance (`inhomOstrowskiDigit_add_int`), `ℤα + ℤ`-coset invariance of
  `GaussWindowOriginCluster α β` (`gaussWindowOriginCluster_add_int_linear_iff`), and the homoclinic
  tail-coalescence theorem showing that for **every** `β' = β + M · cfReal b + K` in the `ℤ · cfReal b + ℤ`
  coset of `β`, any 3-zero barrier `d_N(β) = d_{N+1}(β) = d_{N+2}(β) = 0` with `0 ≤ q_N(β) + M < Q_N`
  forces **literal equality of all future remainders and digits** `z_m(β') = z_m(β)` and
  `d_m(β') = d_m(β)` for every `m ≥ N` (`inhomOstrowski_homoclinic_tail_coalescence`); specializes
  to `α = √2` (`T^{2s} b₂ = b₂`, `D_{2s - 1}^{-1} = (3 + 2√2)^s ∈ ℤ[√2]×`) to establish exact
  Pell-unit digit-shift renormalization `d_m((3 + 2√2)^s β) = d_{2s + m}(β)` across every post-barrier
  tail (`sqrt2_pell_unit_exact_digit_shift_renormalization`); and constructs the 4-state integer
  binary addition carry automaton `κ_N(β₁, β₂) = E_N(β₁) + E_N(β₂) - E_N(β₁ + β₂) ∈ {-1, 0, 1, 2}`
  (when `∀ n, 2 ≤ b n`, and `|κ_N| ≤ 2` universally) satisfying
  `d_N(β₁) + d_N(β₂) - d_N(β₁ + β₂) = κ_{N+1} + b_N κ_N - κ_{N-1}`
  (`ostrowskiAddCarry_exact_automaton`).
* `CarryWronskianConvolutionAndBiquadraticUnitSymmetry.lean` — Sturm–Liouville discrete Green's
  second identity, Carry–Wronskian 2D convolution collapse, `Bad(ℝ)`-free subquadratic `p^{3/2}`
  quantum carry cancellation, exact `↔` even-shift renormalization, and biquadratic `(2 + √3)^r`
  Pell-unit orbit symmetry: proves the universal continuant Green's second identity
  `∑_{k ∈ [A, B]} (f_k (Δ_b^+ g)_k + (Δ_b f)_k g_k) = W(f, g)_B - W(f, g)_{A - 1}`
  (`continuant_greens_second_identity`), collapsing `p` times the finite-window Green's potential
  and 2D Ostrowski double sum across **any** one-sided zero run `[A, B]` of `±p β` into the exact
  integer carry dot product `∑_{j ∈ [u, U]} (-1)^j c_j γ_j ∈ ℤ` plus boundary Wronskians whose
  `O(p)` carry magnitude cancels `1 / p` identically
  (`ostrowskiGreensPotential_carry_wronskian_collapse`,
  `ostrowskiSignedWord_mod_p_carry_cancellation_bound`); proves shifted Ostrowski block gap
  separation and `Bad(ℝ)`-free telescoping bounds to establish modulo-`p` quantum carry
  cancellation whenever `p < cfDen (cfShift b u) W`
  (`universal_subquadratic_carry_cancellation_zero_run_bound`), breaking the single-multiplier `p²`
  barrier for `α = √2` down to **`p √p = p^{3/2}`**, sharpening the `(√2, β)` zero-run ceiling
  under `q ‖q √2‖ ‖q β‖ ≥ η₀ > 0` from quartic `O(p⁴)` down to cubic
  `η₀² (1 + √2)^L < 3686400 p³` (`L ≤ 3 log_{1+√2} P + O(1)`), and proving
  `LittlewoodPair (Real.sqrt 2) β` from any subcubic zero-run sequence `p_n³ / (1 + √2)^{L_n} → 0`
  (`sqrt2_subquadratic_p_three_halves_zero_run_bound`,
  `sqrt2_cubic_ostrowski_zero_run_ceiling_of_lower_bound`,
  `littlewoodPair_sqrt2_of_subcubic_ostrowski_zero_runs`); proves the exact necessary-and-sufficient
  (`↔`) even-shift renormalization criterion `d_{2s}(β) < b(2 s)` holding unconditionally across
  all even zero-run indices (`inhomOstrowski_even_shift_renormalization_iff`); and proves exact
  base-`b` Ostrowski digit isomorphism between Pell-unit geometric powers `±(x₁ + y₁ √d)^r` /
  `±(x₁ + y₁ √d)^r √d` and coprime integer multiples `±Y_r √d` / `±X_r √d`, yielding the subcubic
  `3 r` single-orbit criterion and consecutive-power `±(2 + √3)^r, ±(2 + √3)^{r+1}` zero-run mutual
  exclusion on `(√2, √3)` (`pellUnitOrbit_ostrowski_digit_isomorphism`,
  `sqrt2_sqrt3_pell3_unit_orbit_subcubic_and_mutual_exclusion`).
* `CoprimeCarryPhaseLockingAndMetallicCubicCeiling.lean` — Exact coprime carry phase-locking,
  inverted-multiplier `1 / max(p₁, p₂)` hyperbolic collapse, `O(1)` critical-threshold coprime &
  `(2 + √3)^r` Pell-unit criteria, self-digit zero-run forcing on `±β`, and uniform metallic /
  `√(a² + 1)` cubic zero-run ceilings: proves that across any window `A ≤ j ≤ B` where coprime
  multipliers `±p₁ β` and `±p₂ β` (`Nat.Coprime p₁ p₂`) both vanish at the `η₀`-independent
  threshold `(p₁ + p₂) (Q_A / Q_{j+1} + Q_j / Q_{B+1}) ≤ 1`, the active carry streams phase-lock to
  a common integer `e_j ∈ {-1, 0, 1}` (`γ^{(1)}_j = p₁ e_j`, `γ^{(2)}_j = p₂ e_j`) and flip
  `max(p₁, p₂)` into the denominator (`Q_j ‖Q_j α‖ ‖Q_j β‖ < T / max(p₁, p₂) ≤ 1 / (max(p₁, p₂)(p₁ + p₂))`)
  (`coprime_zero_run_carry_phase_locking_and_hyperbolic_collapse`); eliminates the `o(2^{L/2})`
  requirement of Phase 24 so a fixed `O(1)` threshold `2 (p₁ + p₂) ≤ 2^{⌊L/2⌋}` as `L → ∞` forces
  `GaussWindowOriginCluster α β ∧ LittlewoodPair α β` across all `(α, β) ∈ (ℝ \ ℚ) × ℝ`, yields
  `η₀`-free range mutual exclusion, and gives the `O(1)` consecutive Pell-unit threshold
  `8 (2 + √3)^{r+1} ≤ (1 + √2)^L` on `(√2, √3)`
  (`littlewoodPair_of_critical_O1_coprime_zero_run_coincidences`,
  `eta_free_coprime_zero_run_mutual_exclusion`,
  `sqrt2_sqrt3_critical_O1_pell3_consecutive_zero_run_criterion`); proves that on `α ∈ Bad(ℝ)`
  coprime phase-locking forces consecutive zero digits in **either `+β` or `-β` itself**
  (`coprime_phase_locking_forces_self_ostrowski_zero_run`); and proves the universal metallic
  continuant sandwich `λ_c^m / 2 ≤ Q_m(c) ≤ λ_c^m` (`c ≥ 1`, `λ_c = (c + √(c² + 4)) / 2`), lifting
  the subquadratic `p √p` bound, cubic `η₀² λ_c^L < 147456 (c + 1)⁴ p³` ceiling, and subcubic
  Littlewood criterion to all metallic irrationals (including `φ = (1 + √5)/2`) and the entire
  `√(a² + 1)` quadratic family (`cfDen_const_metallic_geometric_sandwich`,
  `metallic_subquadratic_p_three_halves_zero_run_bound`,
  `metallic_cubic_ostrowski_zero_run_ceiling_of_lower_bound`,
  `littlewoodPair_sqrt_sq_add_one_of_subcubic_ostrowski_zero_runs`).
* `NegationAutomatonAndDisjointPrimeZeroRunPacking.lean` — Two-state `{0, 1}` Boolean negation
  carry automaton, exact single-stream `(0, 0, ...)` vs `(b_k, 0, b_{k+2}, 0, ...)` dichotomy,
  maximal-alternating wave conservation law, single-stream `+√3` Ostrowski equivalence (`-√3`
  eliminated), and disjoint prime zero-run Cesàro packing obstruction: proves that `0 ∈ ℝ` has
  identically vanishing inhomogeneous Ostrowski remainders, digits, and two-sided errors
  (`inhomOstrowski_at_zero`), collapsing the negation carry stream
  `κ_N(β) = ostrowskiAddCarry b β (-β) N` to a **2-state `{0, 1}` Boolean automaton** whenever
  `∀ n, 2 ≤ b n` (`ostrowskiNegationCarry_two_state_boolean_automaton`); proves that across any
  `-β` zero run `[A, B]` (`1 ≤ A`, `A + 4 ≤ B`), `+β` on `[A + 2, B - 2]` either vanishes
  identically or alternates `(b_k, 0, b_{k+2}, 0, ...)`
  (`negation_zero_run_exact_single_stream_dichotomy`), and proves the `Bad(ℝ)`-free remainder
  invariant `z_{A + 2t}(β) - D_{A + 2t - 1} = z_A(β) - D_{A - 1}` producing
  `1 ≤ q^* = Q_{A - 1} - q_A(β) ≤ Q_{A - 1}` with `‖-q^* cfReal b - β‖ < 2 / Q_{A + 2 R}`
  (`maximal_alternating_wave_exact_invariant_and_approx`); establishes the complete single-stream
  `+√3` equivalence `TwistedInhomogeneousDecay 2 √3 ↔ (HasArbitrarilyLongOstrowskiZeroRuns √2 √3 ∨ HasArbitrarilyLongOstrowskiMaxAltRuns √2 √3)`
  forcing `LittlewoodPair √2 √3` (`sqrt2_sqrt3_single_stream_plus_sqrt3_equivalence`); and proves
  pairwise disjointness and exact Cesàro packing `∑_{p ∈ P_set} Z_p.card ≤ M - N₀` across all
  primes / pairwise-coprime multipliers up to `(1 + √2)^L / 8` on putative counterexamples
  (`disjoint_coprime_zero_run_cesaro_packing_bound`,
  `sqrt2_sqrt3_prime_zero_run_cesaro_packing`).

* `CrossCarrySyzygyAndSuperQuadraticPacking.lean` — Universal `Bad(ℝ)`-free maximal-alternating
  wave ↔ negation zero-run equivalence, single-stream `+p β` / `+p √3` multiplicative dichotomy,
  exact cross-carry 2-mode decomposition & coprime defect carry cancellation, super-quadratic
  `2 L / 3` metallic / `(√2, √3)` ceilings & prime Cesàro packing, `(Δ + 1)`-amplified left-maximal
  shift-overlap exclusion, and 3-multiplier full-horizon (`P ≪ λ^L`) Wronskian syzygies: proves the
  universal `Bad(ℝ)`-free lower bound `1 / (2 Q_{n + 1}) < D_n` and telescoping sum
  `∑_{i < W} b_{u + i} D_{u + i} < 2 / Q_u`, showing that any `R`-period maximal-alternating wave
  of `+γ` (`A ≥ 1`, `R ≥ 4`) forces `-γ` to have `2 R - 6` consecutive zero digits on
  `[A + 1, A + 2 R - 6]` and hence forces `LittlewoodPair α β` for every `α ∈ ℝ \ ℚ`, `β ∈ ℝ`, and
  `r₀ + r₁ α + r₂ β` (`r₂ ≠ 0`) (`universal_maxAlt_wave_forces_negation_zero_run`,
  `littlewoodPair_universal_of_rat_linear_maxAlt_waves`); eliminates `-p β` globally from Phase 23's
  multiplicative existence theorem whenever `2 ≤ b_n ≤ B` so for every `L ≥ 1` some
  `1 ≤ p ≤ 16 (B + 1)^{2 L + 8}` (`1 ≤ p ≤ 16 · 9^{L + 4}` on `(√2, √3)`) produces infinitely many
  length-`2 L` zero runs or `L`-period maximal-alternating waves in **`+p β` (`+p √3`) alone**
  (`single_stream_positive_mul_infinite_zero_or_maxAlt_dichotomy`,
  `sqrt2_sqrt3_positive_mul_single_stream_dichotomy`); proves that the cross-carry defect
  `δ_k = p₂ γ₁(k) - p₁ γ₂(k) ∈ ℤ` satisfies `(Δ_b^+ δ)_k = 0`, admits an exact 2-mode decomposition
  `(δ_j : ℝ) = C_past D_j + (-1)^j C_fut Q_j`, and obeys the `W`-free telescoping bound
  `|Ψ(r)| < (p₁ + p₂) (2 Q_A / Q_u + Q_{u + W} / Q_{B + 1})`, yielding simultaneous modulo-`p₁` and
  modulo-`p₂` carry cancellation (`crossCarry_defect_exact_homogeneous_and_telescoping_bound`,
  `universal_coprime_defect_carry_cancellation_zero_run_bound`); breaks Phase 27's `λ^{L / 2}`
  coprime barrier up to **`λ^{2 L / 3}`** (`η₀ λ_c^{2 L} < 13498368 (c + 1)^4 (p₁ + p₂)^3` whenever
  `1 ≤ η₀ max(p₁, p₂)²`), derives the unconditional sub-`2/3` coprime and `(2 + √3)^r` consecutive
  Pell-unit criteria, extends disjoint prime Cesàro packing on `(√2, √3)` up to
  `8746942464 p³ ≤ η₀ (1 + √2)^{2 L}`, and proves `(Δ + 1)`-amplified left-maximal shift-overlap
  packing `(Δ + 1) ∑_{p ∈ P_set} |M_pos(p)| ≤ M + Δ - N₀`
  (`metallic_two_thirds_coprime_zero_run_ceiling_of_lower_bound`,
  `littlewoodPair_metallic_of_sub_two_thirds_coprime_zero_runs`,
  `sqrt2_sqrt3_pell3_two_thirds_consecutive_zero_run_criterion`,
  `sqrt2_sqrt3_superquadratic_two_thirds_prime_cesaro_packing`,
  `amplified_leftMaximal_shift_overlap_cesaro_packing`); and reaches the full linear-exponent
  horizon `432 max(p₁, p₂, p₃) T_M T_{M + 1} ≤ 1` (`6912 (c + 1) max(p₁, p₂, p₃) ≤ λ_c^L`) for any
  three multipliers, forcing a bounded nonzero integer syzygy `u ∈ ℤ³ \ {0}` (`u · p = 0`)
  annihilating both the carry streams across `[A - 1, B + 1]` and the boundary prefix convergents
  and remainders (`three_multiplier_full_horizon_wronskian_syzygy`,
  `metallic_three_multiplier_full_horizon_syzygy`).

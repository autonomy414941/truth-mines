# `TruthMines.GoldbachSpectralReflection`

Pure-kernel Lean 4 formalization of **unimodular divisor-reflection operators, genuinely sub-threshold reductions (`≤ ⌊√(m - 3)⌋` and `< m / pMin`), closed factor-reflection Markov dynamics, composite-reflection bootstrap percolation sufficiency, and prime-marginal-preserving elementary/sieve method barriers** for the **Binary Goldbach Conjecture** ($2N = p + q$ with odd primes $p, q \ge 3$).

## Mathematical Overview & Main Results

### 1. Unimodular Divisor-Reflection Kernel & Sub-Threshold Reductions (`UnimodularDivisorReflection.lean`)

On $\{1, \dots, m - 1\}$, write the divisor incidence matrix as $D = I + D_0$, where $(D_0)_{a, c} = \mathbf{1}_{c \mid a,\, c < a}$ is strictly lower-triangular and nilpotent, and let $(J_m)_{c, d} = \mathbf{1}_{c + d = m}$ be the additive reflection involution. Because every proper divisor satisfies $c \le a / 2$, proper-divisor reflection vanishes identically:

$$D_0 J_m D_0^T = 0 \qquad \text{and} \qquad L R = 0 \quad (L = D_0,\; R = J_m D_0^T J_m).$$

Consequently:
- **Exact Three-Valued Symmetric Kernel (`divisorReflectionKernelEntry_closed_form`, `divisorReflectionKernelEntry_bounds_and_symm`)**: $G_m = D J_m D^T = J_m + D_0 J_m + J_m D_0^T$ takes values exclusively in $\{0, 1, 2\}$, with $(G_m)_{a, b} = 0$ for $a + b < m$, $1$ for $a + b = m$, and $\mathbf{1}_{(m - a) \mid b} + \mathbf{1}_{(m - b) \mid a}$ for $a + b > m$.
- **Radical Resolvent & Central-Bulk Schur Identity (`divisor_sum_primeIndicatorLogWeight_eq_radicalLogWeight`, `centralCoprimeBulk_kernel_eq_additiveReflection`, `centralCoprimeBulk_primeGoldbach_schur_identity`, `binaryGoldbach_iff_subLeastPrimeFringe_disjunction`)**: For $\tilde{u}_c = \mathbf{1}_{\text{Prime}(c)} \log c$, $D \tilde{u} = \tilde{\ell}$ with $\tilde{\ell}_a = \log \operatorname{rad}(a)$. Partitioning the coprime interior locus $\mathcal{U}_m^\circ = \{2 \le a \le m - 2 : \gcd(a, m) = 1\}$ at $m / p_{\min}$ (where $p_{\min} \ge 3$ lower-bounds primes not dividing $m$), $G_m$ collapses identically to $J_m$ on the central bulk $\mathcal{C} = [\lceil m / p_{\min}\rceil, m - \lceil m / p_{\min}\rceil] \cap \mathcal{U}_m^\circ$, yielding the exact Schur-complement identity relating central-bulk prime pairs to radical log-correlations and `leftCoprimeFringe m pMin`.
- **Genuine Sub-Threshold Reductions Eliminating Large Primality Tests & `a.primeFactors` (`binaryGoldbach_iff_sqrtOddPrimeWindow_sieve`, `rightFringe_prime_iff_no_subFringePrime_dvd`, `centralCoprimeBulk_trueSubFringePrimeLog_eq_primeLog`, `binaryGoldbach_iff_trueSubFringe_reduction`)**:
  - `binaryGoldbach_iff_sqrtOddPrimeWindow_sieve` reduces `IsBinaryGoldbachSum m` for every even $m \ge 6$ exclusively to trial-division non-divisibility against `sqrtOddPrimeWindow m` ($\{3 \le r \le \lfloor\sqrt{m - 3}\rfloor : r \text{ prime}\}$).
  - `binaryGoldbach_iff_trueSubFringe_reduction` eliminates `Nat.Prime (m - p)`, `Nat.Prime (m / 2)`, and `radicalLogWeight` (`a.primeFactors`) altogether: (i) the midpoint $m / 2$ is tested only against `sqrtOddPrimeWindow m` ($\le \lfloor\sqrt{m - 3}\rfloor$); (ii) for every $p \in \text{subFringePrimes } m\; p_{\min}$ ($p < m / p_{\min}$), primality of $m - p$ holds iff no $q \in \text{subFringePrimes } m\; p_{\min}$ divides $m - p$ (e.g., for $m = 60, p_{\min} = 7, p = 7$, $53$ is certified purely by $7 \nmid 53$); and (iii) on $\mathcal{C}$, `trueSubFringePrimeLog m pMin a` reconstructs $\mathbf{1}_{\text{Prime}(a)} \log a$ solely from $\log a$ and bounded prime-power divisibility by $q \in \text{subFringePrimes } m\; p_{\min}$.

### 2. Closed Factor-Reflection Markov Operator, Pillai Sinks & Bootstrap Percolation (`FactorReflectionMarkovAndSinks.lean`)

On the active coprime odd prime locus $\mathcal{P}_m = \{3 \le p \le m - 3 : p \text{ prime},\; p \nmid m\}$ (for even $m \ge 8$), every prime divisor of $m - p$ lies back inside $\mathcal{P}_m$ (`primeFactors_sub_subset_coprimePrimeLocus`), making the logarithmic factor-reflection matrix

$$(M_m)_{p, q} = \frac{v_q(m - p) \log q}{\log(m - p)} \qquad (p, q \in \mathcal{P}_m)$$

an exact row-stochastic Markov operator (`factorReflectionMarkov_row_sum_eq_one`) with **zero state leakage**.

- **Necessary and Sufficient Stationary-Measure Criterion (`binaryGoldbach_iff_stationarySupportAboveThird`)**: For every even $m \ge 8$, `IsBinaryGoldbachSum m` holds if and only if either $m / 2$ is an odd prime or $M_m$ admits a stationary probability distribution $\pi M_m = \pi$ assigning strictly positive mass to $\{q \in \mathcal{P}_m : 3 q > m - 3\}$. Establishing that such a stationary distribution carries positive mass above $(m - 3) / 3$ remains equivalent to the open Binary Goldbach problem.
- **Coupled Pillai Characterization of Minimal Counterexample Sinks (`no_singleton_reflectionClosedPrimeSet`, `two_element_exception_sink_pillai_system`)**: No singleton subset $\{q\} \subseteq \mathcal{P}_m$ can be reflection-closed (`m - q` cannot be a power of `q` when `q ∤ m`), and every two-element reflection-closed sink $\{p, q\}$ ($p < q$) in a hypothetical Goldbach counterexample satisfies the coupled exponential Pillai system

  $$p + q^a = m = q + p^b \qquad (a, b \ge 2,\; p^2 < m,\; q^2 < m),$$

  whose unique odd prime-power collision $q^a - q = p^b - p$ below $10^9$ occurs at $3^7 - 3 = 2184 = 13^3 - 13$ ($m = 2200$).
- **Composite-Reflection Bootstrap Percolation Sufficiency (`empty_compositeReflectionCore_implies_binaryGoldbach`)**: Starting from $S_0(m) = \{p \in \mathcal{P}_m : m - p \text{ composite}\}$ and iteratively pruning any $p \in S_k$ for which $m - p$ has a prime factor outside $S_k$ yields a stabilized core `compositeReflectionCore m` ($S_\infty(m)$). Core extinction ($S_\infty(m) = \emptyset$) is a **sufficient condition** proving `IsBinaryGoldbachSum m`, while general core extinction remains open and is registered as two frontier conjectures (`MultiplesOfSixCompositeReflectionCoreExtinction` and `EventualCompositeReflectionCoreExtinction`, motivated by empirical checks across $8 \le m \le 50,000$ where all $8,332$ multiples of $6$ in $[12, 50000]$ and all even $6144 \le m \le 50,000$ have empty cores).

### 3. Prime-Marginal-Preserving Shift Obstruction, Titchmarsh Hyperbola Separation & Joint-Parity Convolutions (`MethodBarriersAndShiftObstructions.lean`)

- **Prime-Marginal-Preserving Qazaqzeh–Rawashdeh Shift Obstruction & Singular-Series Jump (`qr_lemma_marginal_identities`, `qr_primeMarginal_preserving_shift_obstruction`, `primeMarginal_zero_goldbach_valid_shift_transition`, `truncatedSingularSeries_adjacent_jump_unbounded`)**:
  - Formalizes Qazaqzeh and Rawashdeh's ordered odd-antidiagonal pair counts $(G_S, H_S, K_S, D_S)$, Lemma 2.4 equations (2)–(3) ($G_S(2x) + H_S(2x) = |I_{2x} \cap S|$ and $D_S(2x) + K_S(2x) = (x - 2) - |I_{2x} \cap S|$), and the four pointwise shift counts $(R_1, R_2, R_3, R_4)$ (`arXiv:2611.09007v1`, November 2026).
  - Along the infinite progression $n = 105 m + 3$ ($m \ge 1$), both $2n - 3 = 3(70 m + 1)$ and $2n - 1 = 5(42 m + 1)$ are composite and the modulo-$105$ wheel bound (`two_mul_oddPrimeMarginal_le_wheel`) gives $2 P_{\text{odd}}(2n) \le n - 3$. Consequently, the explicit odd subset $S = \{3, 5, \dots, 2 P_{\text{odd}}(2n) + 1\}$ (`initialOddSubset (oddPrimeMarginal (2 * n))`) **retains the exact true odd-prime marginals** and satisfies Lemma 2.4 equations (2)–(3) on all three consecutive targets $2n - 2, 2n, 2n + 2$, places $(3, 2x - 3)$ in the $(\text{Prime}, \text{Composite})$ class $K_S(2x)$ at all three levels, induces a valid shift-transition witness (`primeMarginal_zero_goldbach_valid_shift_transition`) with positive `PC` marginals, yet has **zero Goldbach pairs** ($G_S(2n - 2) = G_S(2n) = G_S(2n + 2) = 0$) and $(R_1, R_2, R_3, R_4) = (0, 0, 0, 1)$ ($R_3 \ne R_4$).
  - Along the odd primorial sequence $N_Y = \prod_{3 \le p \le Y} p$, the truncated singular series drops to $\mathfrak{S}_Y(2 N_Y + 2) = 2$ while $\mathfrak{S}_Y(2 N_Y) / \mathfrak{S}_Y(2 N_Y + 2) \ge 1 + k / 4$ at $Y = 2^{k + 1}$ diverges to $+\infty$.
- **Titchmarsh Hyperbola Rough-Semiprime Elimination vs. Balanced-Triple Nullspace (`titchmarshHyperbolaDefect_eq_middleDivisors_card`, `titchmarshHyperbolaDefect_rough_semiprime_pos`, `titchmarshHyperbolaDefect_balanced_triple_eq_zero`)**: Above $D^2$, $\Delta_D(n) = \tau(n) - 2 \#\{u \mid n : u \le D\} = \#\{w \mid n : D < w \text{ and } D < n / w\} \ge 0$ vanishes on every prime $q > D \ge 1$ and satisfies $\Delta_D(p q) \ge 1$ on every rough semiprime ($p, q > D$), yet vanishes identically on balanced three-prime products $p q r > D^2$ with $p < q < r \le D < p q$.
- **Joint-Parity Liouville Spoof & Exact Square-Convolution Identity (`jointParitySpoofWeight_prime_prime_eq_zero`, `jointParitySpoofWeight_prime_semiprime_eq_two`, `jointParitySpoofWeight_three_eightyOne_nonChen_witness`, `twistedDivisor_convolution_eq_square_convolution`, `twistedDivisor_convolution_eq_zero_of_not_isSquare`)**: Proves that $\mu_{\text{odd}}(a, b) = 1 - \lambda(a)\lambda(b)$ vanishes on all prime pairs, assigns weight $2$ to all Chen $(1, 2)$ pairs, is **not** Chen-supported (since $\mu_{\text{odd}}(3, 81) = 2$ although $81 = 3^4$ has $\Omega(81) = 4$), and satisfies the exact finite Dirichlet convolution identity

  $$((\lambda \cdot \tau) * \tau)(n) = (\mathbf{1}_\square * \mathbf{1}_\square)(n),$$

  which is nonnegative for all $n$ and vanishes identically on every non-square integer $n$.

## Module Layout

| File | Description |
| :--- | :--- |
| `Defs.lean` | Core definitions: Goldbach predicates, coprime reflection zones, `sqrtOddPrimeWindow`, `subFringePrimes`, `trueSubFringePrimeLog`, divisor-reflection kernel, factor-reflection Markov entries, percolation iterates, Qazaqzeh–Rawashdeh antidiagonal/shift counts, Titchmarsh defect, Liouville convolutions, and truncated singular series |
| `UnimodularDivisorReflection.lean` | $D_0 J_m D_0^T = 0$, $L R = 0$, $\{0, 1, 2\}$ closed form of $G_m$, radical log identity $D \tilde{u} = \tilde{\ell}$, central-bulk collapse $G_m|_{\mathcal{C}\times\mathcal{C}} = J_m|_{\mathcal{C}\times\mathcal{C}}$, and genuinely sub-threshold reductions (`≤ ⌊√(m - 3)⌋` and `< m / pMin` without `radicalLogWeight`) |
| `FactorReflectionMarkovAndSinks.lean` | Row-stochasticity of $M_m$ on $\mathcal{P}_m$, stationary-measure Goldbach `↔` criterion, singleton non-closure, coupled Pillai system for two-prime sinks, and `compositeReflectionCore` percolation sufficiency |
| `MethodBarriersAndShiftObstructions.lean` | Prime-marginal-preserving Qazaqzeh–Rawashdeh Lemma 2.4 shift obstruction (`n = 105 m + 3`, `R_3 ≠ R_4`), unbounded primorial singular-series jumps, Titchmarsh hyperbola separation & balanced-triple nullspace, non-Chen `(3, 81)` witness, and $((\lambda \cdot \tau) * \tau) = \mathbf{1}_\square * \mathbf{1}_\square$ |
| `Questions.lean` | `@[open_question]` frontier registry for the three settled structural/barrier suites and three open conjectures (`BinaryGoldbachConjecture`, `MultiplesOfSixCompositeReflectionCoreExtinction`, `EventualCompositeReflectionCoreExtinction`) |

## References

- K. Qazaqzeh and A. Rawashdeh, *"An Elementary Proof of the Binary Goldbach Conjecture"*, preprint (`arXiv:2611.09007v1`, November 2026).
- J. Li and J. Liu, *"Theorem $(1 + 1.9)$ on the Goldbach Conjecture"*, preprint (`arXiv:2606.05224`, August 2026).
- J. Pintz and I. Althöfer, *"Dense Subsets of Primes and Additive Representations"*, preprint (`arXiv:2610.15559v1`, October 2026).

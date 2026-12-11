# `TruthMines.GoldbachSpectralReflection`

Pure-kernel Lean 4 formalization of **unimodular divisor-reflection operators, central-bulk Schur-complement elimination, closed factor-reflection Markov dynamics, composite-reflection bootstrap percolation, and elementary/sieve method barriers** for the **Binary Goldbach Conjecture** ($2N = p + q$ with odd primes $p, q \ge 3$).

## Mathematical Overview & Main Results

### 1. Unimodular Divisor-Reflection Kernel & Sub-$m / p_{\min}$ Schur-Complement Reduction (`UnimodularDivisorReflection.lean`)

On $\{1, \dots, m - 1\}$, write the divisor incidence matrix as $D = I + D_0$, where $(D_0)_{a, c} = \mathbf{1}_{c \mid a,\, c < a}$ is strictly lower-triangular and nilpotent, and let $(J_m)_{c, d} = \mathbf{1}_{c + d = m}$ be the additive reflection involution. Because every proper divisor satisfies $c \le a / 2$, proper-divisor reflection vanishes identically:

$$D_0 J_m D_0^T = 0 \qquad \text{and} \qquad L R = 0 \quad (L = D_0,\; R = J_m D_0^T J_m).$$

Consequently:
- **Exact Three-Valued Symmetric Kernel (`divisorReflectionKernelEntry_closed_form`, `divisorReflectionKernelEntry_bounds_and_symm`)**: $G_m = D J_m D^T = J_m + D_0 J_m + J_m D_0^T$ takes values exclusively in $\{0, 1, 2\}$, with $(G_m)_{a, b} = 0$ for $a + b < m$, $1$ for $a + b = m$, and $\mathbf{1}_{(m - a) \mid b} + \mathbf{1}_{(m - b) \mid a}$ for $a + b > m$.
- **Radical Resolvent Identity (`divisor_sum_primeIndicatorLogWeight_eq_radicalLogWeight`)**: Replacing von Mangoldt $\Lambda$ by the prime-only logarithmic vector $\tilde{u}_c = \mathbf{1}_{\text{Prime}(c)} \log c$ evaluates $D \tilde{u} = \tilde{\ell}$ where $\tilde{\ell}_a = \log \operatorname{rad}(a)$ eliminates all higher prime-power noise $p^k$ ($k \ge 2$).
- **Central-Bulk Identity & Schur-Complement Elimination (`centralCoprimeBulk_kernel_eq_additiveReflection`, `centralCoprimeBulk_primeGoldbach_schur_identity`, `binaryGoldbach_iff_subLeastPrimeFringe_disjunction`)**: On the peeled coprime interior locus $\mathcal{U}_m^\circ = \{2 \le a \le m - 2 : \gcd(a, m) = 1\}$, let $p_{\min} \ge 3$ be a lower bound on primes not dividing $m$. Partition $\mathcal{U}_m^\circ$ at $m / p_{\min}$ into `(leftCoprimeFringe, centralCoprimeBulk, rightCoprimeFringe)`. On the central bulk $\mathcal{C} = [\lceil m / p_{\min}\rceil, m - \lceil m / p_{\min}\rceil] \cap \mathcal{U}_m^\circ$ (comprising $85.7\%$ of $\mathcal{U}_{60}^\circ$ when $p_{\min} = 7$), $G_m|_{\mathcal{C} \times \mathcal{C}} = J_m|_{\mathcal{C} \times \mathcal{C}}$ identically, and every element of $\mathcal{C}$ is either prime or divisible by a prime strictly below $m / p_{\min}$. Eliminating $\mathcal{C}$ via Schur complement gives an exact `↔` equivalence for `IsBinaryGoldbachSum m` involving **zero primes $\ge m / p_{\min}$**.

### 2. Closed Factor-Reflection Markov Operator, Pillai Sinks & Bootstrap Percolation (`FactorReflectionMarkovAndSinks.lean`)

On the active coprime odd prime locus $\mathcal{P}_m = \{3 \le p \le m - 3 : p \text{ prime},\; p \nmid m\}$ (for even $m \ge 8$), every prime divisor of $m - p$ lies back inside $\mathcal{P}_m$ (`primeFactors_sub_subset_coprimePrimeLocus`), making the logarithmic factor-reflection matrix

$$(M_m)_{p, q} = \frac{v_q(m - p) \log q}{\log(m - p)} \qquad (p, q \in \mathcal{P}_m)$$

an exact row-stochastic Markov operator (`factorReflectionMarkov_row_sum_eq_one`) with **zero state leakage**.

- **Necessary and Sufficient Stationary-Measure Criterion (`binaryGoldbach_iff_stationarySupportAboveThird`)**: For every even $m \ge 8$, `IsBinaryGoldbachSum m` holds if and only if either $m / 2$ is an odd prime or $M_m$ admits a stationary probability distribution $\pi M_m = \pi$ assigning strictly positive mass to $\{q \in \mathcal{P}_m : 3 q > m - 3\}$.
- **Coupled Pillai Characterization of Minimal Counterexample Sinks (`no_singleton_reflectionClosedPrimeSet`, `two_element_exception_sink_pillai_system`)**: No singleton subset $\{q\} \subseteq \mathcal{P}_m$ can be reflection-closed (`m - q` cannot be a power of `q` when `q ∤ m`), and every two-element reflection-closed sink $\{p, q\}$ ($p < q$) in a hypothetical Goldbach counterexample satisfies the coupled exponential Pillai system

  $$p + q^a = m = q + p^b \qquad (a, b \ge 2,\; p^2 < m,\; q^2 < m),$$

  whose unique odd prime-power collision $q^a - q = p^b - p$ below $10^9$ occurs at $3^7 - 3 = 2184 = 13^3 - 13$ ($m = 2200$).
- **Composite-Reflection Bootstrap Percolation (`empty_compositeReflectionCore_implies_binaryGoldbach`)**: Starting from $S_0(m) = \{p \in \mathcal{P}_m : m - p \text{ composite}\}$ and iteratively pruning any $p \in S_k$ for which $m - p$ has a prime factor outside $S_k$ yields a stabilized core `compositeReflectionCore m` ($S_\infty(m)$) whose emptiness unconditionally proves `IsBinaryGoldbachSum m`. Across all $24,997$ even integers $8 \le m \le 50,000$, $S_\infty(m) = \emptyset$ holds for **$8,332 / 8,332$ ($100\%$) of multiples of $6$** (`MultiplesOfSixCompositeReflectionCoreExtinction`) and for **every even integer $6144 \le m \le 50,000$** (`EventualCompositeReflectionCoreExtinction`, with only $\{128, 1718, 1862, 1928, 2200, 6142\}$ nonempty below $6144$).

### 3. Shift-Conservation Underdetermination, Titchmarsh Hyperbola Separation & Joint-Parity Convolutions (`MethodBarriersAndShiftObstructions.lean`)

- **Shift-Conservation Underdetermination & Adjacent Singular-Series Jump (`zero_goldbach_admits_valid_shift_transition`, `truncatedSingularSeries_adjacent_jump_unbounded`)**: Formalizes the odd-pair shift-conservation identities of Qazaqzeh and Rawashdeh (`arXiv:2611.09007v1`, November 2026), proving that (i) every admissible pair-count transition $T \le T'$ admits a nonnegative transition solution with zero Goldbach pairs (`ppCount = 0`, `ppNext = 0`), and (ii) along the odd primorial sequence $N_Y = \prod_{3 \le p \le Y} p$, the truncated singular series drops to $\mathfrak{S}_Y(2 N_Y + 2) = 2$ while $\mathfrak{S}_Y(2 N_Y) / \mathfrak{S}_Y(2 N_Y + 2) \ge 1 + k / 4$ at $Y = 2^{k + 1}$ diverges to $+\infty$.
- **Titchmarsh Hyperbola Rough-Semiprime Elimination vs. Balanced-Triple Nullspace (`titchmarshHyperbolaDefect_eq_middleDivisors_card`, `titchmarshHyperbolaDefect_rough_semiprime_pos`, `titchmarshHyperbolaDefect_balanced_triple_eq_zero`)**: Above $D^2$, $\Delta_D(n) = \tau(n) - 2 \#\{u \mid n : u \le D\} = \#\{w \mid n : D < w \text{ and } D < n / w\} \ge 0$ vanishes on every prime $q > D \ge 1$ and satisfies $\Delta_D(p q) \ge 1$ on every rough semiprime ($p, q > D$), eliminating rough Chen $P_2$ terms without linear-sieve remainders, yet vanishes identically on balanced three-prime products $p q r > D^2$ with $p < q < r \le D < p q$.
- **Joint-Parity Liouville Spoof & Square-Convolution Identity (`jointParitySpoofWeight_prime_prime_eq_zero`, `jointParitySpoofWeight_prime_semiprime_eq_two`, `twistedDivisor_convolution_eq_square_convolution`, `twistedDivisor_convolution_eq_zero_of_not_isSquare`)**: Proves that $\mu_{\text{odd}}(a, b) = 1 - \lambda(a)\lambda(b)$ vanishes on all prime pairs while assigning weight $2$ to all Chen $(1, 2)$ pairs, and proves the exact finite Dirichlet convolution identity

  $$((\lambda \cdot \tau) * \tau)(n) = (\mathbf{1}_\square * \mathbf{1}_\square)(n),$$

  explaining why one- and two-dimensional Selberg-squared $\tau$-twisted sieve weights experience exact cancellation on all non-square moduli and converge to the parity barrier ($4$ in 1D, $6$ in 2D).

## Module Layout

| File | Description |
| :--- | :--- |
| `Defs.lean` | Core definitions: Goldbach predicates, coprime reflection zones, divisor-reflection kernel, factor-reflection Markov entries, percolation iterates, Titchmarsh defect, Liouville convolutions, and truncated singular series |
| `UnimodularDivisorReflection.lean` | $D_0 J_m D_0^T = 0$, $L R = 0$, $\{0, 1, 2\}$ closed form of $G_m$, radical log identity $D \tilde{u} = \tilde{\ell}$, central-bulk collapse $G_m|_{\mathcal{C}\times\mathcal{C}} = J_m|_{\mathcal{C}\times\mathcal{C}}$, and sub-$m / p_{\min}$ Schur-complement equivalence |
| `FactorReflectionMarkovAndSinks.lean` | Row-stochasticity of $M_m$ on $\mathcal{P}_m$, stationary-measure Goldbach `↔` criterion, singleton non-closure, coupled Pillai system for two-prime sinks, and `compositeReflectionCore` percolation sufficiency |
| `MethodBarriersAndShiftObstructions.lean` | Shift-conservation underdetermination, unbounded primorial singular-series jumps, Titchmarsh hyperbola rough-semiprime separation & balanced-triple nullspace, and $((\lambda \cdot \tau) * \tau) = \mathbf{1}_\square * \mathbf{1}_\square$ |
| `Questions.lean` | `@[open_question]` frontier registry for the three settled structural/barrier suites and three open conjectures (`BinaryGoldbachConjecture`, `MultiplesOfSixCompositeReflectionCoreExtinction`, `EventualCompositeReflectionCoreExtinction`) |

## References

- K. Qazaqzeh and M. Rawashdeh, *"An Elementary Proof of the Binary Goldbach Conjecture"*, preprint (`arXiv:2611.09007v1`, November 2026).
- J. Li and J. Liu, *"Theorem $(1 + 1.9)$ on the Goldbach Conjecture"*, preprint (`arXiv:2606.05224`, August 2026).
- J. Pintz and I. Althöfer, *"Dense Subsets of Primes and Additive Representations"*, preprint (`arXiv:2610.15559v1`, October 2026).

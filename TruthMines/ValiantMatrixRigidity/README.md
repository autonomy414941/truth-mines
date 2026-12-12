# Valiant's Matrix Rigidity Problem: Improved Ternary Walsh–Hadamard Quadratic-Logarithmic Bounds and Critical Phase Transition

Valiant (MFCS 1977) introduced **matrix rigidity** $R_M^{\mathbb{F}}(r)$—the minimum number of entries of an $N \times N$ matrix $M$ over a field $\mathbb{F}$ that must be altered to drop its rank over $\mathbb{F}$ to at most $r$—and proved via a DAG wire-cut separator argument that $R_M^{\mathbb{F}}(\Omega(N / \log \log N)) \ge N^{1 + \varepsilon}$ implies superlinear size lower bounds against logarithmic-depth fan-in-bounded linear circuits computing $x \mapsto M x$. Alman and Williams (STOC 2017) proved that the $2^n \times 2^n$ Walsh–Hadamard matrix $H_n[x, y] = (-1)^{|x \wedge y|}$ ($N = 2^n$) fails Valiant's linear-rank rigidity target over **every** field $\mathbb{F}$: altering at most $O_q(N^{1/q})$ entries per row drops the rank of $H_n$ to $O_q(N^{1 - c_q})$.

In August 2026, Alman (`arXiv:2608.06592`, Theorem 1) proved the first constant-error **superlogarithmic-rank** rigidity bound for $H_n$ over a finite field, showing over $\mathbb{F}_3$ that

$$R_{H_n}^{\mathbb{F}_3}\!\left(\left\lfloor \frac{n^2}{80} \right\rfloor\right) > \frac{2^{2n}}{100} \qquad \text{for all } n \ge 2000.$$

This directory gives a self-contained pure-kernel Lean 4 formalization of Valiant's circuit-separator reduction, the universal Alman–Williams sublinear-rank non-rigidity theorem over arbitrary fields, **strict improvements over Alman's August 2026 quadratic-logarithmic rigidity record** across both rank constant and dimension threshold (together with constant-fraction rigidity up to the phase transition), and a **sharp machine-checked obstruction theorem** pinpointing the exact phase transition of Alman's signed-column phase method at

$$\delta_* = \frac{2 - \sqrt{3}}{3} \approx 0.089316.$$

| Corruption Fraction $\delta$ | Prior Best Known Over $\mathbb{F}_3$ | New Pure-Kernel Verified Bound | Theorem Identifier |
| :--- | :--- | :--- | :--- |
| $\delta = 1/100$ ($1\%$) | $\lfloor n^2 / 80 \rfloor$ for $n \ge 2000$ (Alman 2026) | $\lfloor n^2 / 16 \rfloor$ for **all** $n \ge 14$ | `walshHadamard_ternary_rigidity_onePercent_div_sixteen` |
| $\delta = 1/100$ ($1\%$) | $\lfloor n^2 / 80 \rfloor$ for $n \ge 2000$ (Alman 2026) | $\lfloor n^2 / 15 \rfloor$ for **all** $n \ge 22$ | `walshHadamard_ternary_rigidity_onePercent_div_fifteen` |
| $\delta = 1/20$ ($5\%$) | Not stated explicitly | $\lfloor n^2 / 32 \rfloor$ for **all** $n \ge 23$ | `walshHadamard_ternary_rigidity_fivePercent_div_thirtyTwo` |
| $\delta = 2/25$ ($8\%$) | Not stated explicitly | $\lfloor n^2 / 135 \rfloor$ for **all** $n \ge 527$ | `walshHadamard_ternary_rigidity_eightPercent_div_hundredThirtyFive` |
| Every $\delta \in (0, \frac{2 - \sqrt{3}}{3})$ | Mentioned qualitatively for small $\delta$ | $\exists c(\delta) > 0, N_{\min},\; \lfloor c(\delta) n^2 \rfloor$ for $n \ge N_{\min}$ | `walshHadamard_ternary_quadratic_rigidity_below_critical_threshold` |
| Every $\delta \in [\frac{2 - \sqrt{3}}{3}, \frac{2}{3}]$ | Open whether signed-column method extends | Unrelaxed Lemma 2 $TT^*$ bound $< 2^n$ ($r < (\log_3 2) n$) for **all** $1 \le k \le n$, **all** $s \in \mathbb{N}$ | `signed_column_phase_method_collapses_at_critical_threshold` |

Whether $H_n$ over $\mathbb{F}_3$ achieves superquadratic-logarithmic rigidity $R_{H_n}^{\mathbb{F}_3}(\omega(n^2)) > \delta \cdot 2^{2n}$ (`WalshHadamardSuperquadraticLogRankRigidity`), whether quadratic-logarithmic rigidity persists above $\delta_* = (2 - \sqrt{3})/3$ (`WalshHadamardSupercriticalTernaryQuadraticRigidity`), and Valiant's original $(c N / \log N, N^{1 + 1/q})$ rigidity conjecture over $\mathbb{F}_3$ (`ValiantMatrixRigidityConjectureOverTernaryField`) remain open.

## Mathematical Architecture

### 1. Square-Root-Free Higher-Even-Moment Hermitian $TT^*$ Engine
Alman (`arXiv:2608.06592`) fixed a single odd moment $s = n + 1$ with probe sparsity $k = n / 4$ in Lemma 2 (via complex polar phases on $s$-fold tensor powers) and used a single Cauchy–Schwarz step inside Proposition 6 to obtain $\lfloor n^2 / 80 \rfloor$ for $n \ge 2000$. We instead pair each complex probe vector with its conjugate $(u \bowtie u)(x, y) = u(x)\overline{u(y)}$ before taking $m$-fold tensor powers (`hermitianSelfPair`, `tensorPowVec`, `fewOutputs_even_moment_bound`), obtaining for **every** even moment $s = 2m$ ($m \in \mathbb{N}$), without polar decompositions or square roots:

$$\mathrm{sig}^{4m} \le M \cdot \mathbb{E}_{\alpha, \beta \in \Omega}\!\left[\lvert\langle p_\alpha, p_\beta\rangle\rvert^{2m}\right].$$

Coupling this with exact Grassmannian intersection-fiber partitioning (`probe_overlap_even_moment_sum_le`) yields the closed-form master criterion (`lt_walshHadamard_ternary_rigidity_of_even_moment`): whenever $4h \le n$ ($k = 2h$) and

$$3^r \sum_{t = 0}^{2h} 2^{-(n - 4h)t} \left(\frac{3}{4}\right)^{2m(2h - t)} < \left(\left(1 - \frac{3}{2}\delta\right)^{2h} - \frac{2^{2h}}{2^n}\right)^{4m},$$

one has $R_{H_n}^{\mathbb{F}_3}(r) > s_{\mathrm{err}}$ for every $\lfloor \delta \cdot 2^{2n} \rfloor \ge s_{\mathrm{err}}$. Optimizing the moment scaling $2m \approx \frac{5}{2}(n - 2k)$ at $k \approx n / 4$ eliminates Alman's single-moment slack, raising the $1\%$-corruption rank bound by $5.33\times$ (to $\lfloor n^2 / 15 \rfloor$ for all $n \ge 22$, and $\lfloor n^2 / 16 \rfloor$ down to $n = 14$ via exact rational finite-window kernel certificates `checkEvenMomentWindow` bridged to the uniform rational asymptotic certificate `lt_rigidity_of_asymptotic_rational_cert`).

### 2. Exact Phase-Transition Obstruction at $\delta_* = (2 - \sqrt{3}) / 3$
Why does the subcritical theorem stop precisely at $\delta_* = (2 - \sqrt{3})/3$?
1. **Ternary Character Lock (`nontrivial_ternary_character_re_im_locked`)**: Every nontrivial additive character $\psi : \mathbb{F}_3 \to \mathbb{C}^\times$ satisfies $\psi(1)^2 + \psi(1) + 1 = 0$, uniquely locking $\operatorname{Re} \psi(\pm 1) = -1/2$ (fixing the signal decay base $\theta(\delta) = 1 - \frac{3}{2}\delta$) and $(\operatorname{Im} \psi(\pm 1))^2 = 3/4$ (fixing the top-degree Walsh–Fourier squared modulus $(3/4)^k$).
2. **Transvection Equidistribution & Top-Mode Sign Orthogonality (`card_indepCubeTuples_topModeFiber`, `sum_topModeSignWeight_cInner_probe_re`, `diagonal_fourier_overlap_moment_ge`)**: An explicit $\mathbb{F}_2$-linear transvection involution shows that the total-XOR map $(z_1, \dots, z_k) \mapsto z_1 \oplus \dots \oplus z_k$ equidistributes `indepCubeTuples n k` across all $2^n - 1$ nonzero vectors of $\mathbb{F}_2^n$. On the $(2^n - 1)^{-1}$ fraction of tuples matching $y_1 \oplus \dots \oplus y_k$, averaging $\operatorname{Re}\langle p_{(y, \varepsilon)}, p_{(z, \varepsilon')}\rangle$ against the $\pm 1$ character $\prod_{j < k} \varepsilon_j \varepsilon'_j$ annihilates all $2^k - 1$ lower Fourier modes and isolates the top mode $u = (\mathrm{true}, \dots, \mathrm{true})$ of weight $(3/4)^k$. By power-mean monotonicity on $\varepsilon' \in \{\pm 1\}^k$, **every** moment $s \in \mathbb{N}$ (odd or even) and **every** probe sparsity $1 \le k \le n$ satisfies

$$\mathbb{E}_{\beta \in \Omega}\!\left[\lvert\langle p_\alpha, p_\beta\rangle\rvert^s\right] \ge \frac{(3/4)^{ks}}{2^n - 1}.$$

3. **Collapse Above $\delta_*$ (`signed_column_phase_method_collapses_at_critical_threshold`)**: Whenever $\delta \in [\frac{2 - \sqrt{3}}{3}, \frac{2}{3}]$, one has $0 \le 1 - \frac{3}{2}\delta \le \frac{\sqrt{3}}{2}$, so $(1 - \frac{3}{2}\delta)^{2ks} \le (3/4)^{ks}$, forcing the unrelaxed Lemma 2 $TT^*$ upper bound on $3^r$ below $2^n - 1 < 2^n$, i.e. $r < (\log_3 2) n = O(\log N)$, uniformly for all $(k, s)$.

## Modules and Main Theorems

- [`CircuitSeparatorAndProductReductions.lean`](CircuitSeparatorAndProductReductions.lean)
  - `rank_le_iff_hasFactorRankLe`, `card_image_mulVec_le_pow`, and `dvirLiu_product_matrixRigidity_le`: equivalence between `Matrix.rank L ≤ r` over any field and outer-product factorization through `Fin r`, finite-field image cardinality bound $\lvert\{L v\}\rvert \le \lvert F\rvert^r$, and Dvir–Liu row-sparse product non-rigidity.
  - `exists_bitCut_wires_le`, `valiant_linearCircuit_rigidity_bound`, and `valiant_circuit_lower_bound_of_matrixRigidity`: Valiant's MFCS 1977 bit-projection wire-cut separator for fan-in-$\Delta$, depth-$2^L$ acyclic linear circuits and the resulting circuit size-depth lower bound reduction.
- [`WalshHadamardPolynomialNonRigidity.lean`](WalshHadamardPolynomialNonRigidity.lean)
  - `walshHadamard_mul_self`, `walshHadamard_rank_eq_two_pow`, and `walshHadamard_charTwo_matrixRigidity_one`: full rank $2^n$ of $H_n$ when $\operatorname{char}(F) \ne 2$ and rank-$1$ collapse when $\operatorname{char}(F) = 2$.
  - `sliceApproxMatrix_eq_walshHadamard_on_band`, `almanWilliams_walshHadamard_combinatorial_bound`, and `almanWilliams_walshHadamard_sublinear_nonrigidity`: division-free integer binomial slice approximation and the full Alman–Williams sublinear-rank, row-sparse non-rigidity theorem over every field $F$.
- [`TernaryPhaseOverlapEngine.lean`](TernaryPhaseOverlapEngine.lean)
  - `cInner_cauchy_schwarz` and `fewOutputs_even_moment_bound`: algebraic Lagrange Cauchy–Schwarz over $\mathbb{C}$ and the square-root-free higher-even-moment Hermitian $TT^*$ organizing inequality.
  - `exists_card_eq_two_pow_of_threeXorClosed` and `threeXorClosed_bernoulliWeight_le`: coordinate-slice proof that nonempty $3$-XOR-closed flats in $\{0, 1\}^k$ have cardinality $2^t$ and $\mathrm{Bernoulli}(3/4)^k$ mass at most $(3/4)^{k - t}$.
  - `card_indepCubeTuples`, `nonIndep_tuples_card_le`, and `grassmann_intersection_tail_le`: exact basis-extension counting in $\mathbb{F}_2^n$ and the Grassmannian subspace-intersection tail bound.
- [`SuperlogRigidityRecordAndBarrier.lean`](SuperlogRigidityRecordAndBarrier.lean)
  - `nontrivial_ternary_character_re_im_locked`, `probe_signal_real_expectation_ge`, `phaseEncode_walshHadamard_probeVec_eq`, `cInner_probe_target_eq`, `probe_overlap_even_moment_sum_le`, and `lt_walshHadamard_ternary_rigidity_of_even_moment`: complete ternary root-of-unity Plancherel engine and master even-moment rigidity criterion.
  - `lt_rigidity_of_checkEvenMomentWindow`, `lt_rigidity_of_asymptotic_rational_cert`, `walshHadamard_ternary_rigidity_onePercent_div_sixteen`, `walshHadamard_ternary_rigidity_onePercent_div_fifteen`, `walshHadamard_ternary_rigidity_fivePercent_div_thirtyTwo`, `walshHadamard_ternary_rigidity_eightPercent_div_hundredThirtyFive`, and `walshHadamard_ternary_quadratic_rigidity_below_critical_threshold`: improved quadratic-logarithmic rigidity bounds across $(0, \frac{2 - \sqrt{3}}{3})$.
  - `card_indepCubeTuples_topModeFiber`, `diagonal_fourier_overlap_moment_ge`, and `signed_column_phase_method_collapses_at_critical_threshold`: universal top-mode overlap lower bound and exact critical collapse on $[\frac{2 - \sqrt{3}}{3}, \frac{2}{3}]$.
- [`Questions.lean`](Questions.lean)
  - Registers the settled propositions `ValiantLinearCircuitRigidityReduction`, `AlmanWilliamsWalshHadamardSublinearNonRigidity`, `ImprovedWalshHadamardTernaryQuadraticRigidity`, and `SignedColumnPhaseMethodCriticalCollapse` alongside the open frontier questions `ValiantMatrixRigidityConjectureOverTernaryField`, `WalshHadamardSuperquadraticLogRankRigidity`, and `WalshHadamardSupercriticalTernaryQuadraticRigidity`.

## References

- L. G. Valiant, *Graph-theoretic arguments in low-level complexity*, Mathematical Foundations of Computer Science (MFCS 1977), Lecture Notes in Computer Science **53**, Springer, 1977, pp. 162–176.
- J. Alman and R. Williams, [*Probabilistic rank and matrix rigidity*](https://arxiv.org/abs/1611.05558), Proceedings of the 49th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2017), pp. 641–652.
- Z. Dvir and A. Liu, [*Fourier and circulant matrices are not rigid*](https://arxiv.org/abs/1901.00865), Theory of Computing **16** (2020), 1–48.
- J. Alman, [*Superlogarithmic-Rank Matrix Rigidity for the Walsh–Hadamard Transform*](https://arxiv.org/abs/2608.06592), August 2026 (`arXiv:2608.06592`).
